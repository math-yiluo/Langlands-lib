import Langlands.GroupScheme.Torus.RationalDensity
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # Density of prime-power torsion in a split torus over an algebraically closed field

For a group scheme `G` over a field `k`, `torsionLocus G ℓ` is the set of underlying points of
the `k`-points of `G` killed by some power of `ℓ`. If `k` is algebraically closed and `ℓ` is a
prime invertible in `k`, this set is dense in the split torus `𝔾_m^I`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory Opposite AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.PrimePowerTorsionLocus

open TorusDensity AddMonoidAlgebra

/-! ### The torsion locus of a group scheme over a field -/

section Locus

variable {k : Type u} [Field k]

/-- The underlying points of the `k`-points of `G` killed by some power of `ℓ`. -/
def torsionLocus (G : Grp (Over (Spec (CommRingCat.of k)))) (ℓ : ℕ) : Set G.X.left :=
  {x | ∃ (n : ℕ) (s : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X),
    s ^ (ℓ ^ n) = 1 ∧ s.left (default : Spec (CommRingCat.of k)) = x}

variable {G H : Grp (Over (Spec (CommRingCat.of k)))} {ℓ : ℕ}

/-- A homomorphism maps the torsion locus of its source into that of its target. -/
theorem mapsTo_torsionLocus (f : G ⟶ H) :
    Set.MapsTo f.hom.hom.left (torsionLocus G ℓ) (torsionLocus H ℓ) := by
  rintro x ⟨n, s, hs, rfl⟩
  refine ⟨n, s ≫ f.hom.hom, ?_, ?_⟩
  · rw [← MonObj.pow_comp, hs, MonObj.one_comp]
  · rw [Over.comp_left, Scheme.Hom.comp_apply]

/-- A homomorphism maps the closure of the torsion locus of its source into the closure of that
of its target. -/
theorem mapsTo_closure_torsionLocus (f : G ⟶ H) :
    Set.MapsTo f.hom.hom.left (closure (torsionLocus G ℓ)) (closure (torsionLocus H ℓ)) :=
  (mapsTo_torsionLocus f).closure f.hom.hom.left.continuous

/-- Density of the torsion locus passes to the target of a homomorphism which is surjective on
underlying points. -/
theorem dense_torsionLocus_of_surjective (f : G ⟶ H)
    (hf : Function.Surjective f.hom.hom.left) (h : Dense (torsionLocus G ℓ)) :
    Dense (torsionLocus H ℓ) :=
  (hf.denseRange.dense_image f.hom.hom.left.continuous h).mono
    (Set.image_subset_iff.mpr (mapsTo_torsionLocus f))

/-- Right translation by a `k`-point, on the underlying point of a `k`-point. -/
theorem mulRight_apply (s t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X) :
    (GrpObj.mulRight t).hom.left (s.left (default : Spec (CommRingCat.of k))) =
      (s * t).left (default : Spec (CommRingCat.of k)) := by
  have h : s ≫ (GrpObj.mulRight t).hom = s * t := by
    change s ≫ ((𝟙 G.X) * (toUnit G.X ≫ t)) = s * t
    rw [MonObj.comp_mul, Category.comp_id, ← Category.assoc]
    have h' : s ≫ toUnit G.X = 𝟙 _ := toUnit_unique _ _
    rw [h', Category.id_comp]
  rw [← Scheme.Hom.comp_apply, ← Over.comp_left, h]

/-- In a commutative group scheme, right translation by a `k`-point killed by a power of `ℓ`
maps the closure of the torsion locus into itself. -/
theorem mulRight_mapsTo_closure [IsCommMonObj G.X]
    (t : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ G.X) (m : ℕ) (ht : t ^ (ℓ ^ m) = 1) :
    Set.MapsTo (GrpObj.mulRight t).hom.left (closure (torsionLocus G ℓ))
      (closure (torsionLocus G ℓ)) := by
  apply Set.MapsTo.closure _ (GrpObj.mulRight t).hom.left.continuous
  rintro x ⟨n, s, hs, rfl⟩
  refine ⟨n + m, s * t, ?_, (mulRight_apply s t).symm⟩
  rw [mul_pow]
  have hs' : s ^ (ℓ ^ (n + m)) = 1 := by rw [pow_add, pow_mul, hs, one_pow]
  have ht' : t ^ (ℓ ^ (n + m)) = 1 := by rw [Nat.add_comm, pow_add, pow_mul, ht, one_pow]
  rw [hs', ht', one_mul]

end Locus

/-! ### Laurent polynomials at prime-power roots of unity -/

section Algebra

/-- The subgroup of elements of a commutative group `M` killed by some power of `ℓ`. -/
def primePowerTorsion (M : Type*) [CommGroup M] (ℓ : ℕ) : Subgroup M where
  carrier := {t | ∃ n : ℕ, t ^ (ℓ ^ n) = 1}
  one_mem' := ⟨0, one_pow _⟩
  mul_mem' := by
    rintro a b ⟨n, ha⟩ ⟨m, hb⟩
    refine ⟨n + m, ?_⟩
    rw [mul_pow, pow_add, pow_mul, ha, one_pow, one_mul, Nat.mul_comm, pow_mul, hb, one_pow]
  inv_mem' := by
    rintro a ⟨n, ha⟩
    exact ⟨n, by rw [inv_pow, ha, inv_one]⟩

variable {k : Type*} [Field k] [IsAlgClosed k] {I : Type*} [Fintype I]

/-- A nonzero Laurent polynomial over an algebraically closed field `k`, in variables indexed by
a finite type `I`, does not vanish at all families `t : I → kˣ` of roots of unity of `ℓ`-power
order, when `ℓ` is a prime invertible in `k`. -/
theorem exists_lev_ne_zero_of_primePowerTorsion (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    {F : AddMonoidAlgebra k (I →₀ ℤ)} (hF : F ≠ 0) :
    ∃ t : I → kˣ, (∃ n : ℕ, t ^ (ℓ ^ n) = 1) ∧ lev k t F ≠ 0 := by
  classical
  by_contra hall
  push Not at hall
  let H := primePowerTorsion (I → kˣ) ℓ
  let χ : (I →₀ ℤ) → H →* k := fun m =>
    { toFun := fun t => (evalMonoid t.1 (.ofAdd m) : k)
      map_one' := by
        change (evalMonoid (1 : I → kˣ) (.ofAdd m) : k) = 1
        rw [evalMonoid_one, Units.val_one]
      map_mul' := fun a b => by
        change (evalMonoid (a.1 * b.1) (.ofAdd m) : k) = _
        rw [evalMonoid_mul, Units.val_mul] }
  have hχ : Function.Injective χ := by
    intro m m' hmm
    ext i
    by_contra hne
    set e : ℤ := m i - m' i with he_def
    have he : e ≠ 0 := sub_ne_zero.mpr hne
    have : NeZero (ℓ : k) := ⟨hℓ⟩
    have hℓ1 : 1 < ℓ := (Fact.out : ℓ.Prime).one_lt
    have hpos : 0 < ℓ ^ e.natAbs := pow_pos (Fact.out : ℓ.Prime).pos _
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot k (ℓ ^ e.natAbs)
    let u : kˣ := (hζ.isUnit hpos.ne').unit
    have hu : IsPrimitiveRoot u (ℓ ^ e.natAbs) := hζ.isUnit_unit hpos.ne'
    let t : I → kˣ := Pi.mulSingle i u
    have htH : t ∈ H := ⟨e.natAbs, by rw [← Pi.mulSingle_pow, hu.pow_eq_one, Pi.mulSingle_one]⟩
    have hev : ∀ m : I →₀ ℤ, evalMonoid t (.ofAdd m) = u ^ m i := by
      intro m
      rw [evalMonoid_eq_prod, Finset.prod_eq_single i]
      · simp [t]
      · intro j _ hj
        simp [t, Pi.mulSingle_eq_of_ne hj]
      · simp
    have h1 := DFunLike.congr_fun hmm ⟨t, htH⟩
    have h2 : u ^ m i = u ^ m' i := by
      apply Units.ext
      change (evalMonoid t (.ofAdd m) : k) = (evalMonoid t (.ofAdd m') : k) at h1
      rw [hev, hev] at h1
      exact h1
    have h3 : u ^ e = 1 := by rw [he_def, zpow_sub, h2, mul_inv_cancel]
    have hdvd := (hu.zpow_eq_one_iff_dvd e).mp h3
    have hdvd' : ℓ ^ e.natAbs ∣ e.natAbs := by
      have := Int.natAbs_dvd_natAbs.mpr hdvd
      simpa using this
    have hlt : e.natAbs < ℓ ^ e.natAbs := Nat.lt_pow_self hℓ1
    have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr he) hdvd'
    omega
  have hli := (linearIndependent_monoidHom H k).comp χ hχ
  apply hF
  have h0 : Finsupp.linearCombination k (fun m => ((χ m : H →* k) : H → k)) F.coeff = 0 := by
    funext t
    have ht := hall t.1 t.2
    rw [lev_coeff_sum, Finsupp.sum] at ht
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_apply, Pi.smul_apply,
      Pi.zero_apply]
    exact ht
  have := linearIndependent_iff.mp hli F.coeff h0
  exact coeff_injective (by simpa using this)

end Algebra

/-! ### Density in the split torus -/

variable {k : Type u} [Field k] [IsAlgClosed k]

/-- The point `Spec k ⟶ Spec k` over `Spec k`, as a morphism to the test object of `k`-algebra
points. -/
def toTestObj : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ testObj k :=
  Over.homMk (𝟙 _) (by rw [testObj_hom]; rfl)

/-- **Prime-power torsion is dense in a split torus.** Let `k` be algebraically closed and `ℓ` a
prime invertible in `k`. The underlying points of the `k`-points of `𝔾_m^I` killed by a power
of `ℓ` are dense in `𝔾_m^I`. -/
theorem dense_torsionLocus_splitTorus (I : Type u) [Fintype I] (ℓ : ℕ) [Fact ℓ.Prime]
    (hℓ : (ℓ : k) ≠ 0) : Dense (torsionLocus (splitTorus (Spec (CommRingCat.of k)) I) ℓ) := by
  classical
  let Λ := splitTorus.laurentIso I (CommRingCat.of k)
  let chart : (splitTorus (Spec (CommRingCat.of k)) I).X.left ≅
      Spec (CommRingCat.of (AddMonoidAlgebra k (I →₀ ℤ))) :=
    (Over.forget _).mapIso ((Grp.forget _).mapIso Λ)
  have hinv : ∀ a, chart.inv (chart.hom a) = a := fun a => by
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  rw [dense_iff_inter_open]
  rintro U hU ⟨x0, hx0⟩
  set W : Set (Spec (CommRingCat.of (AddMonoidAlgebra k (I →₀ ℤ)))) := chart.inv ⁻¹' U with hW
  have hWo : IsOpen W := hU.preimage chart.inv.continuous
  have hwW : chart.hom x0 ∈ W := by
    rw [hW, Set.mem_preimage, hinv]
    exact hx0
  obtain ⟨_, ⟨F, rfl⟩, hFw, hFW⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens
      (R := AddMonoidAlgebra k (I →₀ ℤ))).exists_subset_of_mem_open hwW hWo
  have hFw' : chart.hom x0 ∈ PrimeSpectrum.basicOpen F := hFw
  have hF : F ≠ 0 := fun h =>
    (PrimeSpectrum.mem_basicOpen _ _).1 hFw' (h ▸ Ideal.zero_mem _)
  obtain ⟨t, ⟨n, htn⟩, ht⟩ := exists_lev_ne_zero_of_primePowerTorsion ℓ hℓ hF
  let y : testObj k ⟶ (splitTorus.laurentGroupScheme I (CommRingCat.of k)).X :=
    (splitTorus.laurentAffinePointsEquiv I (CommRingCat.of k) (testAlg k)).symm t
  let s := toTestObj ≫ y ≫ Λ.inv.hom.hom
  have hyl : y.left = Spec.map (CommRingCat.ofHom
      (lev k t : AddMonoidAlgebra k (I →₀ ℤ) →+* k)) := by
    rw [laurent_point_left I y]
    simp only [y, MulEquiv.apply_symm_apply]
  have hs : s.left (default : Spec (CommRingCat.of k)) =
      chart.inv (y.left (default : Spec (CommRingCat.of k))) := by
    simp only [s, Over.comp_left, Scheme.Hom.comp_apply]
    rfl
  refine ⟨s.left (default : Spec (CommRingCat.of k)), ?_, n, s, ?_, rfl⟩
  · rw [hs]
    change y.left (default : Spec (CommRingCat.of k)) ∈ W
    apply hFW
    have hmem : PrimeSpectrum.comap (lev k t : AddMonoidAlgebra k (I →₀ ℤ) →+* k)
        (default : PrimeSpectrum k) ∈ PrimeSpectrum.basicOpen F := by
      rw [PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal,
        Ideal.mem_comap, Ideal.eq_bot_of_prime (default : PrimeSpectrum k).asIdeal,
        Ideal.mem_bot]
      exact ht
    have h2 : y.left (default : Spec (CommRingCat.of k)) =
        PrimeSpectrum.comap (lev k t : AddMonoidAlgebra k (I →₀ ℤ) →+* k)
          (default : PrimeSpectrum k) := by
      have h3 := congrArg (fun g : Spec (CommRingCat.of k) ⟶
        Spec (CommRingCat.of (AddMonoidAlgebra k (I →₀ ℤ))) => g (default : Spec _)) hyl
      exact h3.trans (by
        rw [Spec.map_apply, CommRingCat.hom_ofHom]
        exact congrArg _ (Subsingleton.elim (α := PrimeSpectrum k) _ _))
    rw [h2]
    exact hmem
  · have hy : y ^ (ℓ ^ n) = 1 := by
      simp only [y]
      rw [← _root_.map_pow, htn, _root_.map_one]
    simp only [s]
    rw [← MonObj.comp_pow, ← MonObj.pow_comp, hy, MonObj.one_comp, MonObj.comp_one]

end Langlands.GroupScheme.PrimePowerTorsionLocus
