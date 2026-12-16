import Langlands.CommutativeAlgebra.ProductDVRValuationStatement
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Algebra.Group.Pi.Units

/-! # Components and normalized valuations of a product of DVRs -/

namespace Langlands.CommutativeAlgebra

universe u v w a b

private theorem labelComponents {R : Type*} [CommRing R]
    {ι : Type*} [Finite ι] (D : ι → Type*) [∀ i, CommRing (D i)] [∀ i, IsDomain (D i)]
    (e : R ≃+* ∀ i, D i) :
    ∃ c : ι ≃ ConnectedComponents (PrimeSpectrum R), ∀ i (p : PrimeSpectrum (D i)),
      ConnectedComponents.mk (PrimeSpectrum.comap ((Pi.evalRingHom D i).comp e.toRingHom) p) =
        c i := by
  let h := (PrimeSpectrum.sigmaToPiHomeo D).trans (PrimeSpectrum.homeomorphOfRingEquiv e).symm
  let : TopologicalSpace ι := ⊥
  let : DiscreteTopology ι := ⟨rfl⟩
  have hfst : Continuous (Sigma.fst : (Σ i, PrimeSpectrum (D i)) → ι) :=
    continuous_sigma_iff.mpr fun _ => continuous_const
  have ht := hfst.comp h.symm.continuous
  let c := fun i => ConnectedComponents.mk (h ⟨i, ⊥⟩)
  have he (i : ι) (p : PrimeSpectrum (D i)) : ConnectedComponents.mk (h ⟨i, p⟩) = c i :=
    TotallyDisconnectedSpace.eq_of_continuous
      (fun q : PrimeSpectrum (D i) => ConnectedComponents.mk (h ⟨i, q⟩))
      (ConnectedComponents.continuous_coe.comp (h.continuous.comp continuous_sigmaMk)) p ⊥
  have hl : Function.LeftInverse ht.connectedComponentsLift c := by
    intro i
    simp [c, Continuous.connectedComponentsLift_apply_coe]
  have hr : Function.RightInverse ht.connectedComponentsLift c := by
    intro x
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe x
    obtain ⟨⟨i, p⟩, rfl⟩ := h.surjective x
    rw [he, hl i]
  exact ⟨⟨c, ht.connectedComponentsLift, hl, hr⟩, he⟩

section
variable {D L : Type*} [CommRing D] [Field L] [Algebra D L] [IsFractionRing D L]
  {π : D}

private theorem exponent_le (hπ : Irreducible π) (u v : Dˣ) (n m : ℤ)
    (h : u • algebraMap D L π ^ n = v • algebraMap D L π ^ m) : n ≤ m := by
  by_contra! hlt
  have hn : algebraMap D L π ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective D L)).2 hπ.ne_zero
  rw [Units.smul_def, Units.smul_def, Algebra.smul_def, Algebra.smul_def] at h
  have hu : IsUnit (u.val * π ^ (n - m).toNat) := by
    have he : u.val * π ^ (n - m).toNat = v.val := by
      apply IsFractionRing.injective D L
      rw [map_mul, map_pow, ← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr hlt.le),
        zpow_sub₀ hn, ← mul_div_assoc, h, mul_div_cancel_right₀ _ (zpow_ne_zero _ hn)]
    rw [he]
    exact v.isUnit
  exact hπ.not_isUnit ((isUnit_pow_iff (by omega : (n - m).toNat ≠ 0)).mp
    (isUnit_of_mul_isUnit_right hu))

private theorem exponent_unique (hπ : Irreducible π) {n m : ℤ} {x : L}
    (h : ∃ u : Dˣ, x = u • algebraMap D L π ^ n)
    (h' : ∃ u : Dˣ, x = u • algebraMap D L π ^ m) : n = m := by
  obtain ⟨u, hu⟩ := h
  obtain ⟨v, hv⟩ := h'
  exact le_antisymm (exponent_le hπ u v n m (hu.symm.trans hv))
    (exponent_le hπ v u m n (hv.symm.trans hu))

end

private theorem liftUnits {R : Type*} [CommRing R] {ι : Type*} {D : ι → Type*}
    [∀ i, CommRing (D i)] (e : R ≃+* ∀ i, D i) (y : ∀ i, D i) (hy : ∀ i, IsUnit (y i)) :
    ∃ x : Rˣ, e x.val = y := by
  obtain ⟨x, hx⟩ := (Pi.isUnit_iff.mpr hy).map e.symm
  exact ⟨x, hx ▸ e.apply_symm_apply y⟩

/-- The exponents in the field factors, transported to the components of the spectrum,
form a surjective homomorphism with kernel the integral units. -/
theorem productDVRValuation : ProductDVRValuationStatement.{u,v,w,a,b} := by
  intro R E _ _ g ι _ D L _ _ _ _ _ _ e f hgf
  obtain ⟨c, hc⟩ := labelComponents D e
  choose π hπ using fun i => IsDiscreteValuationRing.exists_irreducible (D i)
  have hn (i : ι) : algebraMap (D i) (L i) (π i) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (D i) (L i))).2 (hπ i).ne_zero
  choose n h using fun (x : Eˣ) (i : ι) =>
    IsDiscreteValuationRing.exists_units_eq_smul_zpow_of_irreducible (hπ i)
      (((x.isUnit.map f).apply i).ne_zero)
  have h1 (i : ι) : n 1 i = 0 := by
    apply exponent_unique (hπ i) (h 1 i)
    exact ⟨1, by simp⟩
  have hmul (x y : Eˣ) (i : ι) : n (x * y) i = n x i + n y i := by
    apply exponent_unique (hπ i) (h (x * y) i)
    obtain ⟨u, hu⟩ := h x i
    obtain ⟨w, hw⟩ := h y i
    refine ⟨u * w, ?_⟩
    rw [Units.val_mul, map_mul, Pi.mul_apply, hu, hw, zpow_add₀ (hn i)]
    simp only [Units.smul_def, Units.val_mul, Algebra.smul_def, map_mul, mul_mul_mul_comm]
  let v : Eˣ →* Multiplicative (ConnectedComponents (PrimeSpectrum R) → ℤ) :=
    { toFun := fun x => Multiplicative.ofAdd (fun j => n x (c.symm j))
      map_one' := congrArg Multiplicative.ofAdd (funext fun j => h1 (c.symm j))
      map_mul' := fun x y => congrArg Multiplicative.ofAdd (funext fun j => hmul x y (c.symm j)) }
  have hv (x : Eˣ) (i : ι) : (v x).toAdd (c i) = n x i := by
    change n x (c.symm (c i)) = _
    rw [c.symm_apply_apply]
  have hext (x : Eˣ) (y : Multiplicative (ConnectedComponents (PrimeSpectrum R) → ℤ))
      (hy : ∀ i, n x i = y.toAdd (c i)) : v x = y := by
    apply Multiplicative.toAdd.injective
    funext j
    obtain ⟨i, rfl⟩ := c.surjective j
    exact (hv x i).trans (hy i)
  refine ⟨c, v, hc, fun i => ⟨π i, hπ i, fun x => ?_⟩, ?_, ?_⟩
  · rw [hv]
    exact h x i
  · intro y
    obtain ⟨x, hx⟩ := liftUnits f
      (fun i => algebraMap (D i) (L i) (π i) ^ y.toAdd (c i))
      (fun i => isUnit_iff_ne_zero.mpr (zpow_ne_zero _ (hn i)))
    refine ⟨x, hext x y fun i => exponent_unique (hπ i) (h x i) ?_⟩
    exact ⟨1, by rw [hx, one_smul]⟩
  · ext x
    rw [MonoidHom.mem_ker, MonoidHom.mem_range]
    constructor
    · intro hx
      have hu (i : ι) : ∃ u : (D i)ˣ, f x.val i = algebraMap (D i) (L i) u.val := by
        obtain ⟨u, hu⟩ := h x i
        refine ⟨u, ?_⟩
        have hn0 : n x i = 0 := (hv x i).symm.trans (by rw [hx]; rfl)
        simpa only [hn0, zpow_zero, Units.smul_def, Algebra.smul_def, mul_one] using hu
      choose u hu using hu
      obtain ⟨z, hz⟩ := liftUnits e (fun i => (u i).val) (fun i => (u i).isUnit)
      refine ⟨z, Units.ext (f.injective ?_)⟩
      change f (g z.val) = f x.val
      funext i
      rw [hgf, hz, hu]
    · rintro ⟨z, rfl⟩
      refine hext _ _ fun i => exponent_unique (hπ i) (h _ i) ?_
      obtain ⟨u, hu⟩ := (z.isUnit.map e).apply i
      refine ⟨u, ?_⟩
      change f (g z.val) i = u • _ ^ (0 : ℤ)
      rw [hgf, ← hu, zpow_zero, Units.smul_def, Algebra.smul_def, mul_one]

end Langlands.CommutativeAlgebra
