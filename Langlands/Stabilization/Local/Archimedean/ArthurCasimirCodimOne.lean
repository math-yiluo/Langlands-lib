import Langlands.Stabilization.Local.Archimedean.ArthurCasimirProjection

/-! # Arthur's constants of degree-two elements -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.Algebra.HarishChandra Langlands.GMFamily
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Archimedean.ArthurCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (D : RealLeviDatum L H E)

local notation "ιU" => UniversalEnvelopingAlgebra.ι ℂ

section Geometry

theorem centralSpace_le : centralSpace D.R ≤ D.a := by
  obtain ⟨h₀, ha⟩ := D.isLeviSpace
  rw [ha]
  unfold leviSpaceOf centralSpace
  exact le_iInf₂ fun α hα => iInf₂_le α (Finset.mem_filter.1 hα).1

theorem mem_centralSpace_iff {z : E} : z ∈ centralSpace D.R ↔ ∀ α ∈ D.R, ⟪α, z⟫ = 0 := by
  simp only [centralSpace, Submodule.mem_iInf, Submodule.mem_orthogonal_singleton_iff_inner_right]

theorem coe_ne_zero_of_norm {X : D.a} (hX : ‖X‖ = 1) : (X : E) ≠ 0 := by
  intro h
  have hXE : ‖(X : E)‖ = 1 := hX
  rw [h, norm_zero] at hXE
  exact zero_ne_one hXE

theorem inner_self_of_norm {X : D.a} (hX : ‖X‖ = 1) : ⟪(X : E), (X : E)⟫ = 1 := by
  have hXE : ‖(X : E)‖ = 1 := hX
  rw [real_inner_self_eq_norm_sq, hXE, one_pow]

/-- In codimension one, `z - ⟪X, z⟫ X ∈ 𝔞_G` for `z ∈ 𝔞_M`. -/
theorem sub_mem_centralSpace (hd : D.codim = 1) {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) {z : E} (hz : z ∈ D.a) :
    z - ⟪(X : E), z⟫ • (X : E) ∈ centralSpace D.R := by
  have hX0 := coe_ne_zero_of_norm D hX
  have hXnc : (X : E) ∉ centralSpace D.R := fun h => hX0 (inner_self_eq_zero.1 (hXc _ h))
  have hle : centralSpace D.R ⊔ ℝ ∙ (X : E) ≤ D.a :=
    sup_le (centralSpace_le D) ((Submodule.span_singleton_le_iff_mem _ _).2 X.2)
  have hinf : centralSpace D.R ⊓ ℝ ∙ (X : E) = ⊥ :=
    disjoint_iff.1 ((Submodule.disjoint_span_singleton' hX0).2 hXnc)
  have hrank := Submodule.finrank_sup_add_finrank_inf_eq (centralSpace D.R) (ℝ ∙ (X : E))
  rw [hinf, finrank_bot, add_zero, finrank_span_singleton hX0] at hrank
  have hd' : Module.finrank ℝ D.a - Module.finrank ℝ (centralSpace D.R) = 1 := hd
  have heq : centralSpace D.R ⊔ ℝ ∙ (X : E) = D.a :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  rw [← heq] at hz
  obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.1 hz
  obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hu
  rw [inner_add_right, hXc w hw, real_inner_smul_right, inner_self_of_norm D hX, zero_add,
    mul_one, add_sub_cancel_right]
  exact hw

/-- In codimension one, `⟪α, z⟫ = ⟪α, X⟫ ⟪X, z⟫` for roots `α` and `z ∈ 𝔞_M`. -/
theorem inner_eq_mul (hd : D.codim = 1) {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) {α : E} (hα : α ∈ D.R) {z : E}
    (hz : z ∈ D.a) : ⟪α, z⟫ = ⟪α, (X : E)⟫ * ⟪(X : E), z⟫ := by
  have h := (mem_centralSpace_iff D).1 (sub_mem_centralSpace D hd hX hXc hz) α hα
  rw [inner_sub_right, real_inner_smul_right] at h
  linarith

/-- In codimension one, the restriction of a root `α` to `𝔞_M` is `⟪α, X⟫ X`. -/
theorem restrictedRoot_eq (hd : D.codim = 1) {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) {α : E} (hα : α ∈ D.R) :
    restrictedRoot D.a α = ⟪α, (X : E)⟫ • X := by
  apply Subtype.ext
  rw [restrictedRoot, Submodule.coe_orthogonalProjectionOnto_apply, Submodule.coe_smul]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (D.a.smul_mem _ X.2) fun w hw => ?_
  rw [inner_sub_left, real_inner_smul_left, inner_eq_mul D hd hX hXc hα hw]
  ring

theorem neg_norm {X : D.a} (hX : ‖X‖ = 1) : ‖-X‖ = 1 := by
  rw [norm_neg]
  exact hX

theorem neg_orthogonal {X : D.a} (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) :
    ∀ z ∈ centralSpace D.R, ⟪((-X : D.a) : E), z⟫ = 0 := by
  intro z hz
  rw [Submodule.coe_neg, inner_neg_left, hXc z hz, neg_zero]

theorem exists_inner_pos {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) : ∃ α ∈ D.R, 0 < ⟪α, (X : E)⟫ := by
  by_contra h
  push Not at h
  have hc : (X : E) ∈ centralSpace D.R := (mem_centralSpace_iff D).2 fun α hα => by
    have h1 := h α hα
    have h2 := h (-α) (neg_mem_R hα)
    rw [inner_neg_left] at h2
    linarith
  have h3 := hXc _ hc
  rw [inner_self_of_norm D hX] at h3
  exact one_ne_zero h3

theorem isRegular_of_unit (hd : D.codim = 1) {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) : IsRegular D.R D.a (X : E) := by
  refine ⟨X.2, fun α hα hres h0 => hres ?_⟩
  rw [restrictedRoot_eq D hd hX hXc hα, h0, zero_smul]

theorem posSet_mem_parabolics (hd : D.codim = 1) {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) :
    posSet D.R (X : E) ∈ parabolics D.R D.a := by
  simp only [parabolics, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨Finset.filter_subset _ _, X, isRegular_of_unit D hd hX hXc, rfl⟩

theorem posSet_eq_of_pos (hd : D.codim = 1) {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) {h : E} (hh : h ∈ D.a)
    (ht : 0 < ⟪(X : E), h⟫) : posSet D.R h = posSet D.R (X : E) := by
  refine Finset.filter_congr fun α hα => ?_
  rw [inner_eq_mul D hd hX hXc hα hh]
  constructor
  · intro h1
    by_contra h2
    push Not at h2
    nlinarith
  · intro h1
    positivity

theorem posSet_ne {X : D.a} (hX : ‖X‖ = 1) (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) :
    posSet D.R (X : E) ≠ posSet D.R ((-X : D.a) : E) := by
  intro h
  obtain ⟨α, hα, hpos⟩ := exists_inner_pos D hX hXc
  have h1 : α ∈ posSet D.R ((-X : D.a) : E) := h ▸ Finset.mem_filter.2 ⟨hα, hpos⟩
  have h2 := (Finset.mem_filter.1 h1).2
  rw [Submodule.coe_neg, inner_neg_right] at h2
  linarith

open Classical in
/-- In codimension one, the chambers are those of `X` and `-X`. -/
theorem parabolics_eq (hd : D.codim = 1) {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) :
    parabolics D.R D.a = {posSet D.R (X : E), posSet D.R ((-X : D.a) : E)} := by
  ext S
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hS
    obtain ⟨h, hreg, rfl⟩ := exists_regular_of_mem_parabolics hS
    rcases lt_trichotomy ⟪(X : E), h⟫ 0 with ht | ht | ht
    · right
      refine posSet_eq_of_pos D hd (neg_norm D hX) (neg_orthogonal D hXc) hreg.1 ?_
      rw [Submodule.coe_neg, inner_neg_left]
      linarith
    · exfalso
      obtain ⟨α, hα, hpos⟩ := exists_inner_pos D hX hXc
      refine hreg.2 α hα ?_ ?_
      · rw [restrictedRoot_eq D hd hX hXc hα]
        exact smul_ne_zero hpos.ne' (fun h0 => coe_ne_zero_of_norm D hX (by rw [h0]; rfl))
      · rw [inner_eq_mul D hd hX hXc hα hreg.1, ht, mul_zero]
    · left
      exact posSet_eq_of_pos D hd hX hXc hreg.1 ht
  · rintro (rfl | rfl)
    · exact posSet_mem_parabolics D hd hX hXc
    · exact posSet_mem_parabolics D hd (neg_norm D hX) (neg_orthogonal D hXc)

end Geometry

section Theta

omit [FiniteDimensional ℝ E] in
theorem det_eq_apply_default {n : Type*} [Unique n] [Fintype n] (inst : DecidableEq n)
    (M : Matrix n n ℝ) : @Matrix.det n inst _ _ _ M = M default default := by
  let _i : DecidableEq n := inst
  exact Matrix.det_unique M

omit [FiniteDimensional ℝ E] in
theorem det_vecMulVec' {n : Type*} [Fintype n] [Nontrivial n] (inst : DecidableEq n)
    (u v : n → ℝ) : @Matrix.det n inst _ _ _ (Matrix.vecMulVec u v) = 0 := by
  let _i : DecidableEq n := inst
  exact Matrix.det_vecMulVec u v

/-- The restricted roots of the chamber of a unit vector `X` are positive multiples of `X`. -/
theorem exists_pos_of_mem_restrictedRoots (hd : D.codim = 1) {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) {v : D.a}
    (hv : v ∈ restrictedRoots D.a (posSet D.R (X : E))) : ∃ t : ℝ, 0 < t ∧ v = t • X := by
  simp only [restrictedRoots, Finset.mem_image] at hv
  obtain ⟨α, hα, rfl⟩ := hv
  obtain ⟨hαR, hpos⟩ := Finset.mem_filter.1 hα
  exact ⟨_, hpos, restrictedRoot_eq D hd hX hXc hαR⟩

theorem exists_pos_of_mem_simpleRoots (hd : D.codim = 1) {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) {v : D.a}
    (hv : v ∈ simpleRoots D.a (posSet D.R (X : E))) : ∃ t : ℝ, 0 < t ∧ v = t • X := by
  simp only [simpleRoots, Finset.mem_filter] at hv
  exact exists_pos_of_mem_restrictedRoots D hd hX hXc hv.1

theorem inner_pos_of_mem_restrictedRoots (hd : D.codim = 1) {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) {v : D.a}
    (hv : v ∈ restrictedRoots D.a (posSet D.R (X : E))) : 0 < ⟪(v : E), (X : E)⟫ := by
  obtain ⟨t, ht, rfl⟩ := exists_pos_of_mem_restrictedRoots D hd hX hXc hv
  rw [Submodule.coe_smul, real_inner_smul_left, inner_self_of_norm D hX, mul_one]
  exact ht

/-- The chamber of a unit vector `X` has a simple root. -/
theorem simpleRoots_nonempty (hd : D.codim = 1) {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) :
    (simpleRoots D.a (posSet D.R (X : E))).Nonempty := by
  obtain ⟨α, hα, hpos⟩ := exists_inner_pos D hX hXc
  have hne : (restrictedRoots D.a (posSet D.R (X : E))).Nonempty := by
    refine ⟨restrictedRoot D.a α, ?_⟩
    simp only [restrictedRoots, Finset.mem_image]
    exact ⟨α, Finset.mem_filter.2 ⟨hα, hpos⟩, rfl⟩
  obtain ⟨v, hv, hmin⟩ :=
    Finset.exists_min_image _ (fun v : D.a => ⟪(v : E), (X : E)⟫) hne
  refine ⟨v, ?_⟩
  simp only [simpleRoots, Finset.mem_filter]
  refine ⟨hv, ?_⟩
  rintro ⟨u, hu, w, hw, rfl⟩
  have h1 := hmin u hu
  have h4 := inner_pos_of_mem_restrictedRoots D hd hX hXc hw
  rw [Submodule.coe_add, inner_add_left] at h1
  linarith

/-- If the Gram volume of the simple roots of the chamber of `X` is nonzero, there is at most one
simple root. -/
theorem simpleRoots_subsingleton (hd : D.codim = 1) {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0)
    (hg : gramVolume (fun v : simpleRoots D.a (posSet D.R (X : E)) => ((v : D.a) : E)) ≠ 0)
    {v w : D.a} (hv : v ∈ simpleRoots D.a (posSet D.R (X : E)))
    (hw : w ∈ simpleRoots D.a (posSet D.R (X : E))) : v = w := by
  by_contra hvw
  apply hg
  have : Nontrivial (simpleRoots D.a (posSet D.R (X : E))) :=
    ⟨⟨⟨v, hv⟩, ⟨w, hw⟩, fun h => hvw (congrArg Subtype.val h)⟩⟩
  have hmat : (Matrix.of fun i j : simpleRoots D.a (posSet D.R (X : E)) =>
      ⟪((i : D.a) : E), ((j : D.a) : E)⟫) =
      Matrix.vecMulVec (fun i : simpleRoots D.a (posSet D.R (X : E)) => ⟪((i : D.a) : E), (X : E)⟫)
        (fun i : simpleRoots D.a (posSet D.R (X : E)) => ⟪((i : D.a) : E), (X : E)⟫) := by
    ext i j
    obtain ⟨s, -, hs⟩ := exists_pos_of_mem_simpleRoots D hd hX hXc i.2
    obtain ⟨t, -, ht⟩ := exists_pos_of_mem_simpleRoots D hd hX hXc j.2
    rw [Matrix.of_apply, Matrix.vecMulVec_apply, hs, ht, Submodule.coe_smul, Submodule.coe_smul,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_left,
      inner_self_of_norm D hX]
    ring
  rw [gramVolume, hmat, det_vecMulVec' _ _ _, Real.sqrt_zero]

theorem apply_ι_smul (ν : D.A →ₗ[ℂ] ℂ) (t : ℝ) (y : D.a) :
    ν ⟨((D.ι (t • y) : H) : L), D.ι_mem_A _⟩ =
      (t : ℂ) * ν ⟨((D.ι y : H) : L), D.ι_mem_A y⟩ := by
  have h : (⟨((D.ι (t • y) : H) : L), D.ι_mem_A _⟩ : D.A) =
      (t : ℂ) • ⟨((D.ι y : H) : L), D.ι_mem_A y⟩ := by
    apply Subtype.ext
    show ((D.ι (t • y) : H) : L) = (t : ℂ) • ((D.ι y : H) : L)
    rw [map_smul]
    rfl
  rw [h, map_smul, smul_eq_mul]

theorem theta_aux {X : D.a} (hX : ‖X‖ = 1) (ν : D.A →ₗ[ℂ] ℂ) {t : ℝ} (ht : 0 < t)
    (s : Finset D.a) (hs : s = {t • X}) :
    ((gramVolume fun v : s => ((v : D.a) : E) : ℝ) : ℂ)⁻¹ *
        ∏ v : s, ν ⟨((D.ι (v : D.a) : H) : L), D.ι_mem_A (v : D.a)⟩ =
      ν ⟨((D.ι X : H) : L), D.ι_mem_A X⟩ := by
  subst hs
  rw [gramVolume, det_eq_apply_default _ _, Fintype.prod_unique]
  have hdef : ((default : ({t • X} : Finset D.a)) : D.a) = t • X := rfl
  rw [Matrix.of_apply, hdef, apply_ι_smul, Submodule.coe_smul, real_inner_smul_left,
    real_inner_smul_right, inner_self_of_norm D hX, mul_one, Real.sqrt_mul_self ht.le]
  have ht' : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  field_simp

/-- `θ_S(ν) = ν(X)` for the chamber `S` of a unit vector `X` orthogonal to `𝔞_G`, when it is
nonzero. -/
theorem theta_posSet (hd : D.codim = 1) {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) (ν : D.A →ₗ[ℂ] ℂ)
    (hθ : D.theta (posSet D.R (X : E)) ν ≠ 0) :
    D.theta (posSet D.R (X : E)) ν = ν ⟨((D.ι X : H) : L), D.ι_mem_A X⟩ := by
  have hg : gramVolume (fun v : simpleRoots D.a (posSet D.R (X : E)) => ((v : D.a) : E)) ≠ 0 := by
    intro h0
    apply hθ
    rw [RealLeviDatum.theta, h0, Complex.ofReal_zero, inv_zero, zero_mul]
  obtain ⟨v₀, hv₀⟩ := simpleRoots_nonempty D hd hX hXc
  have hs : simpleRoots D.a (posSet D.R (X : E)) = {v₀} :=
    Finset.eq_singleton_iff_unique_mem.2
      ⟨hv₀, fun w hw => simpleRoots_subsingleton D hd hX hXc hg hw hv₀⟩
  obtain ⟨t, ht, rfl⟩ := exists_pos_of_mem_simpleRoots D hd hX hXc hv₀
  unfold RealLeviDatum.theta
  exact theta_aux D hX ν ht _ hs

end Theta

section Constants

theorem homogeneousEvaluation_neg_smul_ι_of_eq_one {A : LieSubalgebra ℂ L} (ν : A →ₗ[ℂ] ℂ)
    {d : ℕ} (hd : d = 1) (c : ℂ) (a : A) :
    homogeneousEvaluation d ν (-(c • SymmetricAlgebra.ι ℂ A a)) = -(c * ν a) := by
  rw [← homogeneousEvaluationLinear_apply, map_neg, map_smul, homogeneousEvaluationLinear_apply,
    homogeneousEvaluation_ι]
  simp [hd]

theorem homogeneousEvaluation_neg_smul_ι_of_ne_one {A : LieSubalgebra ℂ L} (ν : A →ₗ[ℂ] ℂ)
    {d : ℕ} (hd : d ≠ 1) (c : ℂ) (a : A) :
    homogeneousEvaluation d ν (-(c • SymmetricAlgebra.ι ℂ A a)) = 0 := by
  rw [← homogeneousEvaluationLinear_apply, map_neg, map_smul, homogeneousEvaluationLinear_apply,
    homogeneousEvaluation_ι]
  simp [hd]

variable [FiniteDimensional ℂ L]

/-- The term of the chamber of `X` in Arthur's constant of `x y + y x`, for `x` and `y` of
`𝔞`-weights `±⟪r, ·⟫`. -/
theorem term_posSet (hAD : ArthurDecompositionStatement.{v}) (hC : IsSplitCartan H)
    (hsymm : ∀ x y : L, D.B x y = D.B y x) (hd : D.codim = 1) {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) (ν : D.A →ₗ[ℂ] ℂ)
    (hθ : D.theta (posSet D.R (X : E)) ν ≠ 0) {r : E} (hr : r ∈ D.R)
    (hrX : ⟪r, (X : E)⟫ ≠ 0) {x y : L}
    (hx : ∀ z : D.a, ⁅((D.ι z : H) : L), x⁆ = ((⟪r, (z : E)⟫ : ℝ) : ℂ) • x)
    (hy : ∀ z : D.a, ⁅((D.ι z : H) : L), y⁆ = -((⟪r, (z : E)⟫ : ℝ) : ℂ) • y) :
    homogeneousEvaluation D.codim ν (arthurProjection (D.P₁ (posSet D.R (X : E))) D.A
        (D.V (posSet D.R (X : E))) (ιU x * ιU y + ιU y * ιU x)) *
      (D.theta (posSet D.R (X : E)) ν)⁻¹ = -(D.B x y * ((|⟪r, (X : E)⟫| : ℝ) : ℂ)) := by
  have hS := posSet_mem_parabolics D hd hX hXc
  have hθX := theta_posSet D hd hX hXc ν hθ
  have hνX : ν ⟨((D.ι X : H) : L), D.ι_mem_A X⟩ ≠ 0 := hθX ▸ hθ
  rw [hθX]
  rcases lt_or_gt_of_ne hrX with hneg | hpos
  · have hrS : -r ∈ posSet D.R (X : E) :=
      Finset.mem_filter.2 ⟨neg_mem_R hr, by rw [inner_neg_left]; linarith⟩
    rw [arthurProjection_neg D hAD hC hS hrS
        (fun z => by rw [hx z, inner_neg_left, Complex.ofReal_neg, neg_neg])
        (fun z => by rw [hy z, inner_neg_left, Complex.ofReal_neg]),
      homogeneousEvaluation_neg_smul_ι_of_eq_one ν hd, restrictedRoot_eq D hd hX hXc (neg_mem_R hr),
      apply_ι_smul, hsymm y x, abs_of_neg hneg, inner_neg_left]
    push_cast
    field_simp
  · have hrS : r ∈ posSet D.R (X : E) := Finset.mem_filter.2 ⟨hr, hpos⟩
    rw [arthurProjection_pos D hAD hC hS hrS hx hy, homogeneousEvaluation_neg_smul_ι_of_eq_one ν hd,
      restrictedRoot_eq D hd hX hXc hr, apply_ι_smul, abs_of_pos hpos]
    field_simp

open Classical in
/-- **Arthur's constant of `x y + y x` in codimension one**: `c(x y + y x) = -2 B(x, y) |⟪r, X⟫|`
for `x` and `y` of `𝔞`-weights `±⟪r, ·⟫`, `r` a root with `⟪r, X⟫ ≠ 0`. -/
theorem arthurConstant_codim_one (hAD : ArthurDecompositionStatement.{v}) (hC : IsSplitCartan H)
    (hsymm : ∀ x y : L, D.B x y = D.B y x) (hd : D.codim = 1) {X : D.a} (hX : ‖X‖ = 1)
    (hXc : ∀ z ∈ centralSpace D.R, ⟪(X : E), z⟫ = 0) (ν : D.A →ₗ[ℂ] ℂ)
    (hθ : ∀ S ∈ parabolics D.R D.a, D.theta S ν ≠ 0) {r : E} (hr : r ∈ D.R)
    (hrX : ⟪r, (X : E)⟫ ≠ 0) {x y : L}
    (hx : ∀ z : D.a, ⁅((D.ι z : H) : L), x⁆ = ((⟪r, (z : E)⟫ : ℝ) : ℂ) • x)
    (hy : ∀ z : D.a, ⁅((D.ι z : H) : L), y⁆ = -((⟪r, (z : E)⟫ : ℝ) : ℂ) • y) :
    D.arthurConstant ν (ιU x * ιU y + ιU y * ιU x) =
      -(2 * D.B x y * ((|⟪r, (X : E)⟫| : ℝ) : ℂ)) := by
  have hX' := neg_norm D hX
  have hXc' := neg_orthogonal D hXc
  have hrX' : ⟪r, ((-X : D.a) : E)⟫ ≠ 0 := by
    rw [Submodule.coe_neg, inner_neg_right]
    exact neg_ne_zero.2 hrX
  rw [RealLeviDatum.arthurConstant, parabolics_eq D hd hX hXc, Finset.sum_pair (posSet_ne D hX hXc),
    term_posSet D hAD hC hsymm hd hX hXc ν (hθ _ (posSet_mem_parabolics D hd hX hXc)) hr hrX hx hy,
    term_posSet D hAD hC hsymm hd hX' hXc' ν (hθ _ (posSet_mem_parabolics D hd hX' hXc')) hr hrX'
      hx hy, Submodule.coe_neg, inner_neg_right, abs_neg]
  ring

/-- `c(x y + y x) = 0` for `x, y ∈ 𝔮` of `𝔞`-weight zero. -/
theorem arthurConstant_zero_weight (hAD : ArthurDecompositionStatement.{v})
    (hC : IsSplitCartan H) (ν : D.A →ₗ[ℂ] ℂ) {x y : L} (hxq : x ∈ rootSubmodule H)
    (hyq : y ∈ rootSubmodule H) (hx : ∀ z : D.a, ⁅((D.ι z : H) : L), x⁆ = 0)
    (hy : ∀ z : D.a, ⁅((D.ι z : H) : L), y⁆ = 0) :
    D.arthurConstant ν (ιU x * ιU y + ιU y * ιU x) = 0 :=
  Finset.sum_eq_zero fun S hS => by
    rw [arthurProjection_zero D hAD hC hS hxq hyq hx hy, ← homogeneousEvaluationLinear_apply,
      map_zero, zero_mul]

/-- `c(x y + y x) = 0` when `d ≠ 1`, for `x` and `y` of `𝔞`-weights `±⟪r, ·⟫` with `r` a root
nonzero on `𝔞`. -/
theorem arthurConstant_of_ne_one (hAD : ArthurDecompositionStatement.{v}) (hC : IsSplitCartan H)
    (hd : D.codim ≠ 1) (ν : D.A →ₗ[ℂ] ℂ) {r : E} (hr : r ∈ D.R)
    (hres : restrictedRoot D.a r ≠ 0) {x y : L}
    (hx : ∀ z : D.a, ⁅((D.ι z : H) : L), x⁆ = ((⟪r, (z : E)⟫ : ℝ) : ℂ) • x)
    (hy : ∀ z : D.a, ⁅((D.ι z : H) : L), y⁆ = -((⟪r, (z : E)⟫ : ℝ) : ℂ) • y) :
    D.arthurConstant ν (ιU x * ιU y + ιU y * ιU x) = 0 :=
  Finset.sum_eq_zero fun S hS => by
    obtain ⟨h, hreg, hSh⟩ := exists_regular_of_mem_parabolics hS
    rcases lt_or_gt_of_ne (hreg.2 r hr hres) with hneg | hpos
    · have hrS : -r ∈ S := by
        rw [hSh]
        exact Finset.mem_filter.2 ⟨neg_mem_R hr, by rw [inner_neg_left]; linarith⟩
      rw [arthurProjection_neg D hAD hC hS hrS
          (fun z => by rw [hx z, inner_neg_left, Complex.ofReal_neg, neg_neg])
          (fun z => by rw [hy z, inner_neg_left, Complex.ofReal_neg]),
        homogeneousEvaluation_neg_smul_ι_of_ne_one ν hd, zero_mul]
    · have hrS : r ∈ S := by
        rw [hSh]
        exact Finset.mem_filter.2 ⟨hr, hpos⟩
      rw [arthurProjection_pos D hAD hC hS hrS hx hy,
        homogeneousEvaluation_neg_smul_ι_of_ne_one ν hd, zero_mul]

end Constants

end Langlands.Stabilization.Local.Archimedean.ArthurCasimir
