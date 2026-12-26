import Langlands.Stabilization.Local.Archimedean.ArthurCasimirChambers

/-! # Arthur's projection on elements of degree at most two -/

noncomputable section

set_option autoImplicit false

open LieModule Langlands.Algebra.HarishChandra Langlands.GMFamily
  Langlands.Algebra.UniversalEnveloping
open scoped RealInnerProductSpace

namespace Langlands.Stabilization.Local.Archimedean.ArthurCasimir

attribute [local instance 100] LieRing.ofAssociativeRing

universe v

variable {L : Type v} [LieRing L] [LieAlgebra ℂ L] {H : LieSubalgebra ℂ L}

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ιU" => UniversalEnvelopingAlgebra.ι ℂ

section Evaluation

variable {A : LieSubalgebra ℂ L}

/-- `homogeneousEvaluation d ν` as a linear map. -/
def homogeneousEvaluationLinear (d : ℕ) (ν : A →ₗ[ℂ] ℂ) : SymmetricAlgebra ℂ A →ₗ[ℂ] ℂ :=
  Polynomial.lcoeff ℂ d ∘ₗ (SymmetricAlgebra.lift (ν.smulRight Polynomial.X)).toLinearMap

theorem homogeneousEvaluationLinear_apply (d : ℕ) (ν : A →ₗ[ℂ] ℂ) (s : SymmetricAlgebra ℂ A) :
    homogeneousEvaluationLinear d ν s = homogeneousEvaluation d ν s := rfl

theorem homogeneousEvaluation_one (d : ℕ) (ν : A →ₗ[ℂ] ℂ) :
    homogeneousEvaluation d ν (1 : SymmetricAlgebra ℂ A) = if d = 0 then 1 else 0 := by
  rw [homogeneousEvaluation, map_one, Polynomial.coeff_one]

theorem homogeneousEvaluation_ι (d : ℕ) (ν : A →ₗ[ℂ] ℂ) (a : A) :
    homogeneousEvaluation d ν (SymmetricAlgebra.ι ℂ A a) = if d = 1 then ν a else 0 := by
  rw [homogeneousEvaluation, SymmetricAlgebra.lift_ι_apply, LinearMap.smulRight_apply,
    Polynomial.coeff_smul, Polynomial.coeff_X]
  rcases eq_or_ne d 1 with rfl | hd
  · simp
  · simp [hd, Ne.symm hd]

end Evaluation

section General

variable {P₁ A V : LieSubalgebra ℂ L}

theorem abelianEnveloping_one : abelianEnveloping A 1 = 1 := by
  simp [abelianEnveloping]

theorem abelianEnveloping_ι (a : A) :
    abelianEnveloping A (SymmetricAlgebra.ι ℂ A a) = ιU (a : L) := by
  have h : SymmetricAlgebra.lift ((SymmetricAlgebra.ι ℂ L) ∘ₗ A.toSubmodule.subtype)
      (SymmetricAlgebra.ι ℂ A a) = SymmetricAlgebra.ι ℂ L (a : L) :=
    SymmetricAlgebra.lift_ι_apply _ _
  rw [abelianEnveloping, LinearMap.comp_apply, AlgHom.toLinearMap_apply, h,
    symmetricAlgebraSymmetrize_ι]

theorem ι_mul_mem_generatorRightIdeal {x : L} (hx : x ∈ P₁) (b : U) :
    ιU x * b ∈ generatorRightIdeal P₁.toSubmodule :=
  Submodule.subset_span ⟨x, hx, b, rfl⟩

theorem ι_mem_oppositeComponent {x : L} (hx : x ∈ V) : ιU x ∈ oppositeComponent A V :=
  Submodule.subset_span ⟨1, 1, Subalgebra.one_mem _, x, hx, by
    rw [abelianEnveloping_one, one_mul, one_mul]⟩

theorem IsArthurDecomposition.add' {Y Z : U} {s t : SymmetricAlgebra ℂ A}
    (h₁ : IsArthurDecomposition P₁ A V Y s) (h₂ : IsArthurDecomposition P₁ A V Z t) :
    IsArthurDecomposition P₁ A V (Y + Z) (s + t) := by
  obtain ⟨Y', hY', Y'', hY'', rfl⟩ := h₁
  obtain ⟨Z', hZ', Z'', hZ'', rfl⟩ := h₂
  exact ⟨Y' + Z', add_mem hY' hZ', Y'' + Z'', add_mem hY'' hZ'', by rw [map_add]; abel⟩

theorem IsArthurDecomposition.smul' (c : ℂ) {Y : U} {s : SymmetricAlgebra ℂ A}
    (h : IsArthurDecomposition P₁ A V Y s) : IsArthurDecomposition P₁ A V (c • Y) (c • s) := by
  obtain ⟨Y', hY', Y'', hY'', rfl⟩ := h
  exact ⟨c • Y', Submodule.smul_mem _ c hY', c • Y'', Submodule.smul_mem _ c hY'', by
    rw [map_smul, smul_add, smul_add]⟩

variable (huniq : ∀ Y : UniversalEnvelopingAlgebra ℂ L, ∃! s, IsArthurDecomposition P₁ A V Y s)
include huniq

theorem arthurProjection_eq {Y : U} {s : SymmetricAlgebra ℂ A}
    (h : IsArthurDecomposition P₁ A V Y s) : arthurProjection P₁ A V Y = s := by
  unfold arthurProjection
  split_ifs with hY
  · exact hY.unique (Classical.choose_spec hY.exists) h
  · exact absurd (huniq Y) hY

theorem isArthurDecomposition_arthurProjection (Y : U) :
    IsArthurDecomposition P₁ A V Y (arthurProjection P₁ A V Y) := by
  unfold arthurProjection
  split_ifs with hY
  · exact Classical.choose_spec hY.exists
  · exact absurd (huniq Y) hY

theorem arthurProjection_add (Y Z : U) :
    arthurProjection P₁ A V (Y + Z) = arthurProjection P₁ A V Y + arthurProjection P₁ A V Z :=
  arthurProjection_eq huniq (IsArthurDecomposition.add'
    (isArthurDecomposition_arthurProjection huniq Y)
    (isArthurDecomposition_arthurProjection huniq Z))

theorem arthurProjection_smul (c : ℂ) (Y : U) :
    arthurProjection P₁ A V (c • Y) = c • arthurProjection P₁ A V Y :=
  arthurProjection_eq huniq
    (IsArthurDecomposition.smul' c (isArthurDecomposition_arthurProjection huniq Y))

theorem arthurProjection_one : arthurProjection P₁ A V 1 = 1 :=
  arthurProjection_eq huniq ⟨0, zero_mem _, 0, zero_mem _, by
    rw [abelianEnveloping_one, zero_add, zero_add]⟩

theorem arthurProjection_ι {x : L} (hx : x ∈ P₁.toSubmodule ⊔ V.toSubmodule) :
    arthurProjection P₁ A V (ιU x) = 0 := by
  obtain ⟨p, hp, v, hv, rfl⟩ := Submodule.mem_sup.1 hx
  exact arthurProjection_eq huniq ⟨ιU p * 1, ι_mul_mem_generatorRightIdeal hp 1, ιU v,
    ι_mem_oppositeComponent hv, by rw [map_zero, add_zero, mul_one, map_add]⟩

/-- `μ(p v + v p) = -a₀` for `p ∈ 𝔭₁`, `v ∈ 𝔤` and `a₀ ∈ A` with `[p, v] - a₀ ∈ 𝔭₁`. -/
theorem arthurProjection_ι_mul_add {p v a₀ : L} (hp : p ∈ P₁) (ha₀ : a₀ ∈ A)
    (h : ⁅p, v⁆ - a₀ ∈ P₁) :
    arthurProjection P₁ A V (ιU p * ιU v + ιU v * ιU p) =
      -SymmetricAlgebra.ι ℂ A ⟨a₀, ha₀⟩ := by
  apply arthurProjection_eq huniq
  refine ⟨ιU p * ιU v + ιU p * ιU v - ιU (⁅p, v⁆ - a₀) * 1,
    sub_mem (add_mem (ι_mul_mem_generatorRightIdeal hp _) (ι_mul_mem_generatorRightIdeal hp _))
      (ι_mul_mem_generatorRightIdeal h _), 0, zero_mem _, ?_⟩
  rw [map_neg, abelianEnveloping_ι, map_sub, LieHom.map_lie, LieRing.of_associative_ring_bracket]
  noncomm_ring

omit huniq in
/-- `μ(x y + y x) = 0` for `x, y ∈ 𝔭₁`. -/
theorem arthurProjection_ι_mul_add_of_mem
    (huniq : ∀ Y : UniversalEnvelopingAlgebra ℂ L, ∃! s, IsArthurDecomposition P₁ A V Y s)
    {x y : L} (hx : x ∈ P₁) (hy : y ∈ P₁) :
    arthurProjection P₁ A V (ιU x * ιU y + ιU y * ιU x) = 0 :=
  arthurProjection_eq huniq ⟨ιU x * ιU y + ιU y * ιU x,
    add_mem (ι_mul_mem_generatorRightIdeal hx _) (ι_mul_mem_generatorRightIdeal hy _), 0,
    zero_mem _, by rw [map_zero, add_zero, add_zero]⟩

end General

section Datum

variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (D : RealLeviDatum L H E) {S : Finset E}

/-- For `x` of `𝔞`-weight `⟪r, ·⟫` and `y` of `𝔞`-weight `-⟪r, ·⟫`,
`[x, y] - B(x, y) r_𝔞 ∈ 𝔪₁`, where `r_𝔞` is the orthogonal projection of `r` to `𝔞`. -/
theorem lie_sub_mem_m₁ (hC : IsSplitCartan H) {r : E} {x y : L}
    (hx : ∀ z : D.a, ⁅((D.ι z : H) : L), x⁆ = ((⟪r, (z : E)⟫ : ℝ) : ℂ) • x)
    (hy : ∀ z : D.a, ⁅((D.ι z : H) : L), y⁆ = -((⟪r, (z : E)⟫ : ℝ) : ℂ) • y) :
    ⁅x, y⁆ - D.B x y • ((D.ι (restrictedRoot D.a r) : H) : L) ∈ D.m₁ := by
  rw [mem_m₁_iff]
  constructor
  · intro w hw
    have h0 : ∀ z : D.a, ⁅((D.ι z : H) : L), ⁅x, y⁆⁆ = 0 := by
      intro z
      rw [leibniz_lie, hx, hy, smul_lie, lie_smul, neg_smul, add_neg_cancel]
    rw [lie_sub, lie_A_eq_zero D h0 hw, lie_smul,
      lie_eq_zero_of_mem_cartan hC.isLieAbelian (A_le D hw) (D.ι _).2, smul_zero, sub_zero]
  · intro u
    rw [LinearMap.map_sub₂, LinearMap.map_smul₂, D.B_real, inner_restrictedRoot, D.B_invariant,
      ← lie_skew, hy, neg_smul, neg_neg, map_smul, smul_eq_mul, smul_eq_mul]
    ring

theorem mem_posSpan_of_lie (W : WeightBasis H) {r : E} (hr : r ∈ S) {x : L}
    (hx : ∀ z : D.a, ⁅((D.ι z : H) : L), x⁆ = ((⟪r, (z : E)⟫ : ℝ) : ℂ) • x) :
    x ∈ posSpan D W S := by
  have h := (lie_eq_smul_iff W (fun z : D.a => D.ι z)
    (fun z : D.a => ((⟪r, (z : E)⟫ : ℝ) : ℂ))).1 hx
  exact (mem_span_weights_iff W (fun χ : H →ₗ[ℂ] ℂ => IsPosOn D S ⇑χ)).2
    fun j hj => ⟨r, hr, h j hj⟩

theorem posSpan_le_P₁ (W : WeightBasis H) (hS : S ∈ parabolics D.R D.a) :
    posSpan D W S ≤ (D.P₁ S).toSubmodule := by
  rw [D.P₁_eq S hS, iSup_isPosOn_eq W]
  exact le_sup_right

theorem m₁_le_P₁ (hS : S ∈ parabolics D.R D.a) : D.m₁.toSubmodule ≤ (D.P₁ S).toSubmodule := by
  rw [D.P₁_eq S hS]
  exact le_sup_left

theorem V_eq_negSpan (W : WeightBasis H) (hS : S ∈ parabolics D.R D.a) :
    (D.V S).toSubmodule = negSpan D W S := by
  rw [D.V_eq S hS, iSup_isNegOn_eq W]

/-- A vector of `𝔮` of `𝔞`-weight zero lies in `𝔪₁`. -/
theorem mem_m₁_of_lie_eq_zero (hC : IsSplitCartan H) {x : L} (hq : x ∈ rootSubmodule H)
    (hx : ∀ z : D.a, ⁅((D.ι z : H) : L), x⁆ = 0) : x ∈ D.m₁ :=
  (mem_m₁_iff D).2 ⟨fun _ hw => lie_A_eq_zero D hx hw,
    fun u => form_cartan_rootSubmodule_eq_zero hC D.B D.B_invariant hq (D.ι u).2⟩

variable [FiniteDimensional ℂ L]

/-- `𝔮 ⊆ 𝔭₁ + 𝔲_{S̄}`. -/
theorem rootSubmodule_le (hC : IsSplitCartan H) (hS : S ∈ parabolics D.R D.a) :
    rootSubmodule H ≤ (D.P₁ S).toSubmodule ⊔ (D.V S).toSubmodule := by
  obtain ⟨W⟩ := hC.nonempty_weightBasis
  rw [rootSubmodule_eq_span W, Submodule.span_le]
  rintro _ ⟨j, hj, rfl⟩
  have hq : W.b j ∈ rootSubmodule H := weightSpace_le_rootSubmodule hj (W.mem j)
  rcases zero_or_isPosOn_or_isNegOn hS (weightSpace_basis_ne_bot W j) with h | h | h
  · refine Submodule.mem_sup_left (m₁_le_P₁ D hS (mem_m₁_of_lie_eq_zero D hC hq fun z => ?_))
    have h1 : ⁅((D.ι z : H) : L), W.b j⁆ = W.w j (D.ι z) • W.b j :=
      (mem_weightSpace _ _).mp (W.mem j) (D.ι z)
    rw [h1, h z, zero_smul]
  · exact Submodule.mem_sup_left (posSpan_le_P₁ D W hS (Submodule.subset_span ⟨j, h, rfl⟩))
  · refine Submodule.mem_sup_right ?_
    rw [V_eq_negSpan D W hS]
    exact Submodule.subset_span ⟨j, h, rfl⟩

/-- Arthur's decompositions for a chamber are unique, given the decomposition theorem. -/
theorem unique_of_hAD (hAD : ArthurDecompositionStatement.{v}) (hC : IsSplitCartan H)
    (hS : S ∈ parabolics D.R D.a) (Y : UniversalEnvelopingAlgebra ℂ L) :
    ∃! s, IsArthurDecomposition (D.P₁ S) D.A (D.V S) Y s :=
  hAD L (D.P₁ S) D.A (D.V S) (isLieAbelian_A D hC) (isCompl_P₁ D hC hS) (A_inf_V D hC hS) Y

/-- `μ_S(x y + y x) = -B(x, y) r_𝔞` for `r ∈ S`, `x` of `𝔞`-weight `⟪r, ·⟫` and `y` of
`𝔞`-weight `-⟪r, ·⟫`. -/
theorem arthurProjection_pos (hAD : ArthurDecompositionStatement.{v}) (hC : IsSplitCartan H)
    (hS : S ∈ parabolics D.R D.a) {r : E} (hr : r ∈ S) {x y : L}
    (hx : ∀ z : D.a, ⁅((D.ι z : H) : L), x⁆ = ((⟪r, (z : E)⟫ : ℝ) : ℂ) • x)
    (hy : ∀ z : D.a, ⁅((D.ι z : H) : L), y⁆ = -((⟪r, (z : E)⟫ : ℝ) : ℂ) • y) :
    arthurProjection (D.P₁ S) D.A (D.V S) (ιU x * ιU y + ιU y * ιU x) =
      -(D.B x y • SymmetricAlgebra.ι ℂ D.A
        ⟨((D.ι (restrictedRoot D.a r) : H) : L), D.ι_mem_A _⟩) := by
  obtain ⟨W⟩ := hC.nonempty_weightBasis
  have hxP : x ∈ D.P₁ S := posSpan_le_P₁ D W hS (mem_posSpan_of_lie D W hr hx)
  have ha₀ : D.B x y • ((D.ι (restrictedRoot D.a r) : H) : L) ∈ D.A :=
    D.A.smul_mem _ (D.ι_mem_A _)
  rw [arthurProjection_ι_mul_add (unique_of_hAD D hAD hC hS) hxP ha₀
    (m₁_le_P₁ D hS (lie_sub_mem_m₁ D hC hx hy)), ← (SymmetricAlgebra.ι ℂ D.A).map_smul]
  rfl

/-- `μ_S(x y + y x) = -B(y, x) r_𝔞` for `r ∈ S`, `x` of `𝔞`-weight `-⟪r, ·⟫` and `y` of
`𝔞`-weight `⟪r, ·⟫`. -/
theorem arthurProjection_neg (hAD : ArthurDecompositionStatement.{v}) (hC : IsSplitCartan H)
    (hS : S ∈ parabolics D.R D.a) {r : E} (hr : r ∈ S) {x y : L}
    (hx : ∀ z : D.a, ⁅((D.ι z : H) : L), x⁆ = -((⟪r, (z : E)⟫ : ℝ) : ℂ) • x)
    (hy : ∀ z : D.a, ⁅((D.ι z : H) : L), y⁆ = ((⟪r, (z : E)⟫ : ℝ) : ℂ) • y) :
    arthurProjection (D.P₁ S) D.A (D.V S) (ιU x * ιU y + ιU y * ιU x) =
      -(D.B y x • SymmetricAlgebra.ι ℂ D.A
        ⟨((D.ι (restrictedRoot D.a r) : H) : L), D.ι_mem_A _⟩) := by
  rw [add_comm]
  exact arthurProjection_pos D hAD hC hS hr hy hx

/-- `μ_S(x y + y x) = 0` for `x, y ∈ 𝔮` of `𝔞`-weight zero. -/
theorem arthurProjection_zero (hAD : ArthurDecompositionStatement.{v}) (hC : IsSplitCartan H)
    (hS : S ∈ parabolics D.R D.a) {x y : L} (hxq : x ∈ rootSubmodule H)
    (hyq : y ∈ rootSubmodule H) (hx : ∀ z : D.a, ⁅((D.ι z : H) : L), x⁆ = 0)
    (hy : ∀ z : D.a, ⁅((D.ι z : H) : L), y⁆ = 0) :
    arthurProjection (D.P₁ S) D.A (D.V S) (ιU x * ιU y + ιU y * ιU x) = 0 :=
  arthurProjection_ι_mul_add_of_mem (unique_of_hAD D hAD hC hS)
    (m₁_le_P₁ D hS (mem_m₁_of_lie_eq_zero D hC hxq hx))
    (m₁_le_P₁ D hS (mem_m₁_of_lie_eq_zero D hC hyq hy))

/-- Arthur's constant at `ν` as a linear form on `U(𝔤)`. -/
def arthurConstantLinear (hAD : ArthurDecompositionStatement.{v}) (hC : IsSplitCartan H)
    (ν : D.A →ₗ[ℂ] ℂ) : UniversalEnvelopingAlgebra ℂ L →ₗ[ℂ] ℂ where
  toFun := D.arthurConstant ν
  map_add' Y Z := by
    simp only [RealLeviDatum.arthurConstant, ← Finset.sum_add_distrib, ← add_mul]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [arthurProjection_add (unique_of_hAD D hAD hC hS)]
    congr 1
    exact map_add (homogeneousEvaluationLinear D.codim ν) _ _
  map_smul' c Y := by
    simp only [RealLeviDatum.arthurConstant, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS => ?_
    rw [arthurProjection_smul (unique_of_hAD D hAD hC hS), ← mul_assoc]
    congr 1
    exact map_smul (homogeneousEvaluationLinear D.codim ν) c _

theorem arthurConstantLinear_apply (hAD : ArthurDecompositionStatement.{v})
    (hC : IsSplitCartan H) (ν : D.A →ₗ[ℂ] ℂ) (Y : UniversalEnvelopingAlgebra ℂ L) :
    arthurConstantLinear D hAD hC ν Y = D.arthurConstant ν Y := rfl

/-- `c(1) = 0` when `d ≥ 1`. -/
theorem arthurConstant_one (hAD : ArthurDecompositionStatement.{v}) (hC : IsSplitCartan H)
    (hd : 1 ≤ D.codim) (ν : D.A →ₗ[ℂ] ℂ) : D.arthurConstant ν 1 = 0 := by
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [arthurProjection_one (unique_of_hAD D hAD hC hS), homogeneousEvaluation_one]
  simp [show D.codim ≠ 0 by omega]

/-- `c(x) = 0` for `x ∈ 𝔮`. -/
theorem arthurConstant_ι (hAD : ArthurDecompositionStatement.{v}) (hC : IsSplitCartan H)
    (ν : D.A →ₗ[ℂ] ℂ) {x : L} (hx : x ∈ rootSubmodule H) : D.arthurConstant ν (ιU x) = 0 := by
  refine Finset.sum_eq_zero fun S hS => ?_
  rw [arthurProjection_ι (unique_of_hAD D hAD hC hS) (rootSubmodule_le D hC hS hx),
    ← homogeneousEvaluationLinear_apply, map_zero, zero_mul]

end Datum

end Langlands.Stabilization.Local.Archimedean.ArthurCasimir
