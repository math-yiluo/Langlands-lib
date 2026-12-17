import Langlands.Ngo.DeltaCodimension.CameralLabel
import Langlands.Ngo.Local.CameralArcProof

/-! # The integral twisted series of a geometric cameral lift -/

set_option autoImplicit false
noncomputable section

universe u v w z

namespace Langlands.Ngo.DeltaCodimension

open RootValuation
open scoped TensorProduct Langlands.Ngo.Local

variable {k ι X Y : Type*} [Field k] [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum ι X Y}

/-- The tame level determined by a generator already detects the quotient. -/
private lemma ker_of_trivial_rotation [IsAlgClosed k] {W : Type*} [Group W] [Finite W]
    (hW : (Nat.card W : k) ≠ 0) (π : Local.Inertia k →* W)
    (ho : IsOpen (π.ker : Set (Local.Inertia k))) (σ : Local.Inertia k)
    (hg : Subgroup.zpowers (π σ) = π.range) (τ : Local.Inertia k)
    (hτ : Local.ActsBy k τ (orderOf (π σ)) 1) : τ ∈ π.ker := by
  obtain ⟨-, -, -, -, ⟨u, hu, -, he⟩, -⟩ := Local.tameFactorization k W hW π ho
  rw [← hg, Nat.card_zpowers] at hu
  apply (he τ).mpr
  simpa only [map_one, one_mul] using hτ u hu

/-- Finiteness of the toral cover gives integrality at every cameral lift. -/
private lemma cameral_integral [Module.Free ℤ X] [Module.Finite ℤ X] [Finite P.weylGroup]
    {a : toralInvariants k P →ₐ[k] PowerSeries k}
    {x : toralAlgebra k X →ₐ[k] Local.GeometricClosure k}
    (hx : Local.IsCameralLift a x) (p : toralAlgebra k X) : DiscIntegral (x p) := by
  have : Module.Finite (toralInvariants k P) (toralAlgebra k X) := toralAlgebra_finite k X ι Y P
  exact IsIntegral.map_of_comp_eq a.toRingHom x.toRingHom
    (RingHom.ext fun f => (hx f).symm) (Algebra.IsIntegral.isIntegral p)

/-- The coefficient of a linear function pairs the character with the
corresponding Lie algebra coefficient. -/
private lemma coeff_toralArc (y : ℕ → Local.toralLie k X) (j : ℕ) (l : X) :
    PowerSeries.coeff j (toralArc y (toralLinear k l)) = y j (1 ⊗ₜ[ℤ] l) := by
  simp [toralArc, toralLinear]

/-- Descend the algebra homomorphism to the series ring and read off its
restriction to the linear generators coefficient by coefficient. -/
private lemma toralArc_of_range {ℓ : ℕ} {σ : Local.Inertia k} {ζ : k}
    (E : KummerSeries k ℓ σ ζ) (x : toralAlgebra k X →ₐ[k] Local.GeometricClosure k)
    (hr : ∀ p, x p ∈ Set.range E.embed) :
    ∃ y : ℕ → Local.toralLie k X, ∀ p, x p = E.embed (toralArc y p) := by
  let e : PowerSeries k →ₐ[k] Local.GeometricClosure k :=
    { E.embed with commutes' := E.constants }
  let t := AlgEquiv.ofInjective e E.injective
  let f := x.codRestrict e.range hr
  let g := t.symm.toAlgHom.comp f
  let y : ℕ → Local.toralLie k X := fun j =>
    (PowerSeries.coeff j).comp (g.toLinearMap.comp (SymmetricAlgebra.ι k _))
  have he : toralArc y = g := by
    apply toralAlgHom_ext
    intro l
    apply PowerSeries.ext
    intro j
    rw [coeff_toralArc]
    rfl
  refine ⟨y, fun p => ?_⟩
  rw [he]
  exact congrArg Subtype.val (t.apply_symm_apply (f p)).symm

/-- Evaluate the orbit equation on the inverse translate of a character to
obtain the contragredient twist. -/
private lemma twisted_of_cameral {σ : Local.Inertia k} {ζ : k} {ℓ : ℕ}
    (E : KummerSeries k ℓ σ ζ) {x : toralAlgebra k X →ₐ[k] Local.GeometricClosure k}
    (h : Local.HasFreeOrbit (LaurentSeries k) (toralAction k P) x)
    {y : ℕ → Local.toralLie k X} (hy : ∀ p, x p = E.embed (toralArc y p)) :
    y ∈ twistedArcs (Local.lieAction k P (Local.cameralMonodromy P x h σ)) ζ := by
  let w := Local.cameralMonodromy P x h σ
  intro j
  rw [weightSpace, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  change ζ ^ j • Local.lieAction k P w (y j) = y j
  apply TensorProduct.AlgebraTensorModule.ext
  intro r l
  rw [TensorProduct.tmul_eq_smul_one_tmul, map_smul, map_smul]
  apply congrArg (r • ·)
  rw [LinearMap.smul_apply, Local.lieAction_apply, smul_eq_mul]
  have he : σ (x (toralLinear k (w⁻¹ • l))) = x (toralAction k P w (toralLinear k (w⁻¹ • l))) :=
    Local.monodromy_spec (LaurentSeries k) (toralAction k P) x h σ _
  rw [toralAction_linear, smul_inv_smul, hy, hy, E.rotate] at he
  have hc := congrArg (PowerSeries.coeff j) (E.injective he)
  rw [PowerSeries.coeff_mk, coeff_toralArc, coeff_toralArc] at hc
  exact hc

/-- The nonzero generic discriminant excludes identically vanishing roots,
so their first nonzero coefficients give a stratum. -/
private lemma stratum_of_cameral [Finite ι] {σ : Local.Inertia k} {ζ : k} {ℓ : ℕ}
    (E : KummerSeries k ℓ σ ζ) {a : toralInvariants k P →ₐ[k] PowerSeries k}
    (ha : a (rootDiscriminant k P) ≠ 0) {x : toralAlgebra k X →ₐ[k] Local.GeometricClosure k}
    (hx : Local.IsCameralLift a x) {y : ℕ → Local.toralLie k X}
    (hy : ∀ p, x p = E.embed (toralArc y p)) {w : P.weylGroup}
    (ht : y ∈ twistedArcs (Local.lieAction k P w) ζ) :
    ∃ m, y ∈ cartanStratum (rootForm k P) (Local.lieAction k P w) ζ m := by
  let := Fintype.ofFinite ι
  have hd : x (rootDiscriminant k P).val ≠ 0 := by
    rw [hx]
    apply (map_ne_zero _).mpr
    exact (map_ne_zero_iff _ (IsFractionRing.injective (PowerSeries k) (LaurentSeries k))).mpr ha
  rw [hy, map_ne_zero_iff _ E.injective, rootDiscriminant_val, map_prod,
    Finset.prod_ne_zero_iff] at hd
  refine ⟨fun i => (toralArc y (toralLinear k (P.root i))).order.toNat, ht, fun i => ?_⟩
  have hc (j : ℕ) : rootForm k P i (y j) =
      PowerSeries.coeff j (toralArc y (toralLinear k (P.root i))) :=
    (coeff_toralArc y j (P.root i)).symm
  simp only [hc]
  exact ⟨fun j hj => PowerSeries.coeff_of_lt_order_toNat j hj,
    PowerSeries.coeff_order (hd i (Finset.mem_univ i))⟩

/-- Every regular generic lift is represented by an integral twisted Cartan
series at the order of its monodromy generator. -/
theorem cameralSeries : CameralSeriesStatement.{u, v, w, z} := by
  intro k ι X Y _ _ _ _ _ _ _ _ _ P _ _ b hb ξ σ hξ hσ a ha x hx h w ζ E
  let π := Local.cameralMonodromy P x h
  obtain ⟨_, ho, -, -, -, hg⟩ :=
    (Local.cameralMonodromyOfRegularArc k ι X Y P b hb a ha).2 x hx
  have hW := (weylOrderUnit k ι X Y P b hb).2.ne_zero
  have hr (p : toralAlgebra k X) : x p ∈ Set.range E.embed := by
    refine (E.image _).mpr ⟨cameral_integral hx p, fun τ hτ => ?_⟩
    have hk := ker_of_trivial_rotation hW π ho σ ((hg ξ hξ).2 σ hσ).1 τ hτ
    exact (Local.mem_ker_monodromy_iff (LaurentSeries k) (toralAction k P) x h τ).mp hk p
  obtain ⟨y, hy⟩ := toralArc_of_range E x hr
  have ht := twisted_of_cameral E h hy
  exact ⟨y, ht, hy, stratum_of_cameral E ha hx hy ht⟩

end Langlands.Ngo.DeltaCodimension
