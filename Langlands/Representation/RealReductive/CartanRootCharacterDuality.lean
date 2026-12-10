import Langlands.Representation.RealReductive.CartanWeylDenominator
import Langlands.Representation.RealReductive.IwasawaLieAlgebra
import Batteries.Tactic.OpenPrivate
import Langlands.Representation.RealReductive.InvariantIntegral
import Langlands.Representation.RealReductive.CartanTraceForm
import Langlands.Representation.RealReductive.CasimirElement

/-!
# Duality of the root characters `ξ_α` and `ξ_{−α}`

For a linear real reductive group `R` and a Lie subalgebra `𝔥` of `𝔤` stable under `†` (for
instance a θ-stable Cartan subalgebra), this module proves that the root characters of `α` and
`−α` are inverse to each other on the Cartan subgroup `H` of `𝔥`:
`ξ_α(h) ξ_{−α}(h) = 1` for every `ℝ`-linear `α : 𝔥 → ℂ` and every `h ∈ H`
(`cartanRootCharacter_mul_neg`).

The proof uses the complex trace form `T(X, Z)`, the base change to `𝔤_ℂ` of the trace form
`Tr_{𝔸/ℝ}(L_{X Z})` of `𝔤` (`complexTraceForm`), and the real-linear map
`τ(a ⊗ X) = ā ⊗ X†` of `𝔤_ℂ` (`complexDagger`):

* `T` is invariant under `Ad(g)` and `T([1 ⊗ Y, X], Z) = −T(X, [1 ⊗ Y, Z])`, so the root spaces
  of `α` and `β` are orthogonal unless `α + β = 0`;
* `Re T(X, τ X) > 0` for `X ≠ 0`, by the positivity of `†`;
* `τ` maps the root space of `α` into a root space, which is that of `−α` by the two previous
  points; so `T` pairs the root spaces of `α` and `−α` nondegenerately;
* `Ad(h)` preserves this pairing, so its determinants on the two spaces are inverse
  (`det_mul_det_eq_one_of_pairing`).
-/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Determinants of maps preserving a nondegenerate pairing**: if `B : V × W → K` is
nondegenerate on both sides and `B (f v) (g w) = B v w`, then `det f · det g = 1`. -/
theorem det_mul_det_eq_one_of_pairing {K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (B : V →ₗ[K] W →ₗ[K] K) (hl : ∀ v, (∀ w, B v w = 0) → v = 0)
    (hr : ∀ w, (∀ v, B v w = 0) → w = 0) (f : V →ₗ[K] V) (g : W →ₗ[K] W)
    (hfg : ∀ v w, B (f v) (g w) = B v w) :
    LinearMap.det f * LinearMap.det g = 1 := by
  have hφ : Function.Injective B.flip := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro w hw
    exact hr w fun v => by simpa using LinearMap.congr_fun hw v
  have hψ : Function.Injective B := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact hl v fun w => by simpa using LinearMap.congr_fun hv w
  have hdim : Module.finrank K W = Module.finrank K (Module.Dual K V) := by
    rw [Subspace.dual_finrank_eq]
    refine le_antisymm ?_ ?_
    · simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hφ
    · simpa [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hψ
  let e : W ≃ₗ[K] Module.Dual K V :=
    LinearEquiv.ofBijective B.flip
      ⟨hφ, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hφ⟩
  have key : f.dualMap ∘ₗ ((e : W →ₗ[K] Module.Dual K V) ∘ₗ g ∘ₗ
      (e.symm : Module.Dual K V →ₗ[K] W)) = LinearMap.id := by
    ext ℓ v
    obtain ⟨w, rfl⟩ := e.surjective ℓ
    simp only [LinearMap.dualMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply, LinearMap.id_apply]
    change B.flip (g w) (f v) = B.flip w v
    rw [LinearMap.flip_apply, LinearMap.flip_apply, hfg]
  have := congrArg LinearMap.det key
  rwa [LinearMap.det_comp, LinearMap.det_dualMap, LinearMap.det_conj, LinearMap.det_id] at this

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

namespace RealReductiveGroup

export private lieAlgebraTraceForm_symmetric lieAlgebraTraceForm_adjoint from Langlands.Representation.RealReductive.CartanWeylDenominator
export private daggerLie_daggerLie from Langlands.Representation.RealReductive.IwasawaLieAlgebra

/-! ### The real trace form -/

/-- `T([Y, A], C) = −T(A, [Y, C])` for the trace form of `𝔤`. -/
theorem lieAlgebraTraceForm_lie_left (Y A C : R.lieAlgebra) :
    R.lieAlgebraTraceForm ⁅Y, A⁆ C = -R.lieAlgebraTraceForm A ⁅Y, C⁆ := by
  simp only [lieAlgebraTraceForm_apply, LieSubalgebra.coe_bracket,
    LieRing.of_associative_ring_bracket, sub_mul, mul_sub, map_sub, neg_sub]
  rw [mul_assoc (Y : 𝔸), regularTrace_mul_swap (Y : 𝔸) ((A : 𝔸) * (C : 𝔸)),
    mul_assoc (A : 𝔸) (C : 𝔸), mul_assoc (A : 𝔸) (Y : 𝔸)]

/-- `0 ≤ T(A, A†)`, with equality only for `A = 0` (`†` is positive). -/
theorem lieAlgebraTraceForm_daggerLie_pos {A : R.lieAlgebra} (hA : A ≠ 0) :
    0 < R.lieAlgebraTraceForm A (R.daggerLie A) := by
  rw [lieAlgebraTraceForm_apply, coe_daggerLie]
  have hne : R.dagger (A : 𝔸) ≠ 0 := by
    intro he
    apply hA
    apply Subtype.ext
    change (A : 𝔸) = 0
    rw [← R.dagger.apply_apply (A : 𝔸), he, R.dagger.apply_zero]
  have hpos := R.dagger_isPositive (R.dagger (A : 𝔸)) hne
  rwa [R.dagger.apply_apply, ← regularTrace_apply] at hpos

theorem lieAlgebraTraceForm_daggerLie_nonneg (A : R.lieAlgebra) :
    0 ≤ R.lieAlgebraTraceForm A (R.daggerLie A) := by
  by_cases hA : A = 0
  · simp [hA]
  · exact (R.lieAlgebraTraceForm_daggerLie_pos hA).le

/-! ### The complex trace form -/

/-- **The complex trace form** of `𝔤_ℂ`: the base change of the trace form of `𝔤`. -/
def complexTraceForm : LinearMap.BilinForm ℂ R.complexLieAlgebra :=
  R.lieAlgebraTraceForm.baseChange ℂ

@[simp] theorem complexTraceForm_tmul (a b : ℂ) (A C : R.lieAlgebra) :
    R.complexTraceForm (a ⊗ₜ A) (b ⊗ₜ C) = R.lieAlgebraTraceForm A C • (a * b) :=
  rfl

theorem complexTraceForm_comm (X Z : R.complexLieAlgebra) :
    R.complexTraceForm X Z = R.complexTraceForm Z X := by
  induction X using TensorProduct.inductionOn with
  | tmul a A =>
    induction Z using TensorProduct.inductionOn with
    | tmul b C => rw [complexTraceForm_tmul, complexTraceForm_tmul, lieAlgebraTraceForm_symmetric,
        mul_comm]
    | add Z₁ Z₂ h₁ h₂ => rw [map_add, h₁, h₂, map_add, LinearMap.add_apply]
  | add X₁ X₂ h₁ h₂ => rw [map_add, LinearMap.add_apply, h₁, h₂, map_add]

theorem complexTraceForm_lie_left (Y : R.lieAlgebra) (X Z : R.complexLieAlgebra) :
    R.complexTraceForm ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, X⁆ Z = -R.complexTraceForm X ⁅(1 : ℂ) ⊗ₜ[ℝ] Y, Z⁆ := by
  have key : R.complexTraceForm.compl₁₂
      (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] Y)) LinearMap.id =
      -R.complexTraceForm.compl₁₂ LinearMap.id
        (LieAlgebra.ad ℂ R.complexLieAlgebra ((1 : ℂ) ⊗ₜ[ℝ] Y)) := by
    refine TensorProduct.AlgebraTensorModule.ext fun a A => ?_
    refine TensorProduct.AlgebraTensorModule.ext fun b C => ?_
    simp only [LinearMap.compl₁₂_apply, LinearMap.id_apply, LinearMap.neg_apply,
      LieAlgebra.ad_apply]
    rw [LieAlgebra.ExtendScalars.bracket_tmul, LieAlgebra.ExtendScalars.bracket_tmul,
      complexTraceForm_tmul, complexTraceForm_tmul, lieAlgebraTraceForm_lie_left, neg_smul,
      one_mul, one_mul]
  simpa only [LinearMap.compl₁₂_apply, LinearMap.id_apply, LinearMap.neg_apply,
    LieAlgebra.ad_apply] using LinearMap.congr_fun₂ key X Z

theorem complexTraceForm_complexAdjoint (g : G) (X Z : R.complexLieAlgebra) :
    R.complexTraceForm (R.complexAdjoint g X) (R.complexAdjoint g Z) = R.complexTraceForm X Z := by
  induction X using TensorProduct.inductionOn with
  | tmul a A =>
    induction Z using TensorProduct.inductionOn with
    | tmul b C => rw [complexAdjoint_tmul, complexAdjoint_tmul, complexTraceForm_tmul,
        complexTraceForm_tmul, lieAlgebraTraceForm_adjoint]
    | add Z₁ Z₂ h₁ h₂ => rw [map_add, map_add, h₁, h₂, map_add]
  | add X₁ X₂ h₁ h₂ => rw [map_add, map_add, LinearMap.add_apply, h₁, h₂, map_add,
      LinearMap.add_apply]

/-! ### The conjugate-linear map `τ(a ⊗ X) = ā ⊗ X†` -/

/-- **The map `τ(a ⊗ X) = ā ⊗ X†`** of `𝔤_ℂ`, real-linear and conjugate-linear over `ℂ`. -/
def complexDagger : R.complexLieAlgebra →ₗ[ℝ] R.complexLieAlgebra :=
  TensorProduct.map (Complex.conjAe.toLinearMap) R.daggerLie

@[simp] theorem complexDagger_tmul (a : ℂ) (A : R.lieAlgebra) :
    R.complexDagger (a ⊗ₜ A) = (starRingEnd ℂ a) ⊗ₜ R.daggerLie A :=
  rfl

theorem complexDagger_smul (z : ℂ) (X : R.complexLieAlgebra) :
    R.complexDagger (z • X) = starRingEnd ℂ z • R.complexDagger X := by
  induction X using TensorProduct.inductionOn with
  | tmul a A => rw [TensorProduct.smul_tmul', complexDagger_tmul, complexDagger_tmul,
      TensorProduct.smul_tmul', smul_eq_mul, smul_eq_mul, map_mul]
  | add X₁ X₂ h₁ h₂ => rw [smul_add, map_add, h₁, h₂, map_add, smul_add]

theorem daggerLie_lie (A C : R.lieAlgebra) :
    R.daggerLie ⁅A, C⁆ = ⁅R.daggerLie C, R.daggerLie A⁆ := by
  apply Subtype.ext
  simp only [coe_daggerLie, LieSubalgebra.coe_bracket, LieRing.of_associative_ring_bracket,
    map_sub, R.dagger.map_mul]

theorem complexDagger_lie (X Z : R.complexLieAlgebra) :
    R.complexDagger ⁅X, Z⁆ = ⁅R.complexDagger Z, R.complexDagger X⁆ := by
  have key : (LieAlgebra.ad ℝ R.complexLieAlgebra).toLinearMap.compr₂ R.complexDagger =
      (LieAlgebra.ad ℝ R.complexLieAlgebra).toLinearMap.flip.compl₁₂ R.complexDagger
        R.complexDagger := by
    refine TensorProduct.ext' fun a A => ?_
    refine TensorProduct.ext' fun b C => ?_
    simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
      LieHom.coe_toLinearMap, LieAlgebra.ad_apply]
    rw [LieAlgebra.ExtendScalars.bracket_tmul, complexDagger_tmul, complexDagger_tmul,
      complexDagger_tmul, LieAlgebra.ExtendScalars.bracket_tmul, daggerLie_lie, map_mul,
      mul_comm]
  simpa only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
    LieHom.coe_toLinearMap, LieAlgebra.ad_apply] using LinearMap.congr_fun₂ key X Z

/-- Every element of `𝔤_ℂ` is `1 ⊗ A + i ⊗ B`. -/
theorem exists_eq_one_tmul_add_I_tmul (X : R.complexLieAlgebra) :
    ∃ A B : R.lieAlgebra, X = (1 : ℂ) ⊗ₜ A + Complex.I ⊗ₜ B := by
  induction X using TensorProduct.inductionOn with
  | tmul a A =>
    refine ⟨a.re • A, a.im • A, ?_⟩
    rw [← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
    conv_lhs => rw [← Complex.re_add_im a]
    rw [TensorProduct.add_tmul]
    congr 1
    simp [Complex.real_smul]
  | add X₁ X₂ h₁ h₂ =>
    obtain ⟨A₁, B₁, rfl⟩ := h₁
    obtain ⟨A₂, B₂, rfl⟩ := h₂
    exact ⟨A₁ + A₂, B₁ + B₂, by rw [TensorProduct.tmul_add, TensorProduct.tmul_add]; abel⟩

/-- `Re T(X, τ X) > 0` for `X ≠ 0`. -/
theorem complexTraceForm_complexDagger_re_pos {X : R.complexLieAlgebra} (hX : X ≠ 0) :
    0 < (R.complexTraceForm X (R.complexDagger X)).re := by
  obtain ⟨A, B, rfl⟩ := R.exists_eq_one_tmul_add_I_tmul X
  have hAB : A ≠ 0 ∨ B ≠ 0 := by
    by_contra h
    push Not at h
    apply hX
    rw [h.1, h.2, TensorProduct.tmul_zero, TensorProduct.tmul_zero, add_zero]
  have hre : (R.complexTraceForm ((1 : ℂ) ⊗ₜ A + Complex.I ⊗ₜ B)
      (R.complexDagger ((1 : ℂ) ⊗ₜ A + Complex.I ⊗ₜ B))).re =
      R.lieAlgebraTraceForm A (R.daggerLie A) + R.lieAlgebraTraceForm B (R.daggerLie B) := by
    simp only [map_add, complexDagger_tmul, LinearMap.add_apply, complexTraceForm_tmul,
      map_one, Complex.conj_I, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im, Complex.neg_re, mul_one, mul_zero, sub_zero,
      one_mul, mul_neg, neg_neg, neg_zero, zero_sub, add_zero, zero_add, Complex.mul_im]
  rw [hre]
  rcases hAB with hA | hB
  · exact add_pos_of_pos_of_nonneg (R.lieAlgebraTraceForm_daggerLie_pos hA)
      (R.lieAlgebraTraceForm_daggerLie_nonneg B)
  · exact add_pos_of_nonneg_of_pos (R.lieAlgebraTraceForm_daggerLie_nonneg A)
      (R.lieAlgebraTraceForm_daggerLie_pos hB)

theorem complexTraceForm_complexDagger_ne_zero {X : R.complexLieAlgebra} (hX : X ≠ 0) :
    R.complexTraceForm X (R.complexDagger X) ≠ 0 := by
  intro h
  have := R.complexTraceForm_complexDagger_re_pos hX
  rw [h, Complex.zero_re] at this
  exact lt_irrefl _ this

/-! ### Root spaces -/

variable {R} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}

/-- Root spaces of `α` and `β` are orthogonal for the complex trace form unless `α + β = 0`. -/
theorem add_eq_zero_of_complexTraceForm_ne_zero {α β : 𝔥 →ₗ[ℝ] ℂ} {X Z : R.complexLieAlgebra}
    (hX : X ∈ R.cartanRootSpace 𝔥 α) (hZ : Z ∈ R.cartanRootSpace 𝔥 β)
    (hXZ : R.complexTraceForm X Z ≠ 0) : α + β = 0 := by
  ext Y
  rw [mem_cartanRootSpace] at hX hZ
  have h := R.complexTraceForm_lie_left (Y : R.lieAlgebra) X Z
  rw [hX Y, hZ Y, map_smul, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul] at h
  have h' : (α Y + β Y) * R.complexTraceForm X Z = 0 := by
    rw [add_mul, h]; ring
  rw [LinearMap.add_apply, LinearMap.zero_apply]
  exact (mul_eq_zero.mp h').resolve_right hXZ

variable (R) in
/-- The functional `Y ↦ −conj(α(Y†))` on a `†`-stable `𝔥`. -/
def daggerConjRoot (h𝔥 : ∀ Y ∈ 𝔥, R.daggerLie Y ∈ 𝔥) (α : 𝔥 →ₗ[ℝ] ℂ) : 𝔥 →ₗ[ℝ] ℂ where
  toFun Y := -starRingEnd ℂ (α ⟨R.daggerLie Y, h𝔥 Y Y.2⟩)
  map_add' Y Y' := by
    have : (⟨R.daggerLie (Y + Y' : 𝔥), h𝔥 _ (Y + Y').2⟩ : 𝔥) =
        ⟨R.daggerLie Y, h𝔥 Y Y.2⟩ + ⟨R.daggerLie Y', h𝔥 Y' Y'.2⟩ :=
      Subtype.ext (by simp)
    rw [this, map_add, map_add, neg_add]
  map_smul' c Y := by
    have : (⟨R.daggerLie (c • Y : 𝔥), h𝔥 _ (c • Y).2⟩ : 𝔥) = c • ⟨R.daggerLie Y, h𝔥 Y Y.2⟩ :=
      Subtype.ext (by simp)
    rw [this, map_smul, RingHom.id_apply, Complex.real_smul, map_mul, Complex.conj_ofReal,
      Complex.real_smul, mul_neg]

/-- `τ` maps the root space of `α` into that of `Y ↦ −conj(α(Y†))`. -/
theorem complexDagger_mem_cartanRootSpace (h𝔥 : ∀ Y ∈ 𝔥, R.daggerLie Y ∈ 𝔥)
    {α : 𝔥 →ₗ[ℝ] ℂ} {X : R.complexLieAlgebra} (hX : X ∈ R.cartanRootSpace 𝔥 α) :
    R.complexDagger X ∈ R.cartanRootSpace 𝔥 (R.daggerConjRoot h𝔥 α) := by
  rw [mem_cartanRootSpace] at hX ⊢
  intro Y
  have h := congrArg R.complexDagger (hX ⟨R.daggerLie Y, h𝔥 Y Y.2⟩)
  rw [complexDagger_lie, complexDagger_tmul, map_one, complexDagger_smul] at h
  simp only [daggerLie_daggerLie] at h
  change ⁅R.complexDagger X, (1 : ℂ) ⊗ₜ[ℝ] (Y : R.lieAlgebra)⁆ = _ at h
  rw [← lie_skew, neg_eq_iff_eq_neg] at h
  rw [h]
  simp [daggerConjRoot, neg_smul]

/-- `τ` maps a nonzero vector of the root space of `α` to a vector of the root space of `−α`
pairing nontrivially with it. -/
theorem complexDagger_mem_neg_and_ne_zero (h𝔥 : ∀ Y ∈ 𝔥, R.daggerLie Y ∈ 𝔥)
    {α : 𝔥 →ₗ[ℝ] ℂ} {X : R.complexLieAlgebra} (hX : X ∈ R.cartanRootSpace 𝔥 α) (hX0 : X ≠ 0) :
    R.complexDagger X ∈ R.cartanRootSpace 𝔥 (-α) ∧
      R.complexTraceForm X (R.complexDagger X) ≠ 0 := by
  have hne := R.complexTraceForm_complexDagger_ne_zero hX0
  have hmem := complexDagger_mem_cartanRootSpace h𝔥 hX
  have hsum := add_eq_zero_of_complexTraceForm_ne_zero hX hmem hne
  have hD : R.daggerConjRoot h𝔥 α = -α :=
    eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact hsum)
  rw [hD] at hmem
  exact ⟨hmem, hne⟩

/-- **`ξ_α(h) ξ_{−α}(h) = 1`** on the Cartan subgroup of a `†`-stable `𝔥`. -/
theorem cartanRootCharacter_mul_neg (h𝔥 : ∀ Y ∈ 𝔥, R.daggerLie Y ∈ 𝔥) (α : 𝔥 →ₗ[ℝ] ℂ)
    (h : R.cartanSubgroup 𝔥) :
    R.cartanRootCharacter 𝔥 α h * R.cartanRootCharacter 𝔥 (-α) h = 1 := by
  apply Units.ext
  rw [Units.val_mul, Units.val_one]
  change LinearMap.det (R.cartanRootAction 𝔥 α h) * LinearMap.det (R.cartanRootAction 𝔥 (-α) h)
    = 1
  refine det_mul_det_eq_one_of_pairing
    (R.complexTraceForm.compl₁₂ (R.cartanRootSpace 𝔥 α).subtype
      (R.cartanRootSpace 𝔥 (-α)).subtype) ?_ ?_ _ _ ?_
  · intro v hv
    by_contra hv0
    have hv0' : (v : R.complexLieAlgebra) ≠ 0 := fun h => hv0 (Subtype.ext h)
    obtain ⟨hmem, hne⟩ := complexDagger_mem_neg_and_ne_zero h𝔥 v.2 hv0'
    exact hne (hv ⟨_, hmem⟩)
  · intro w hw
    by_contra hw0
    have hw0' : (w : R.complexLieAlgebra) ≠ 0 := fun h => hw0 (Subtype.ext h)
    obtain ⟨hmem, hne⟩ := complexDagger_mem_neg_and_ne_zero h𝔥 w.2 hw0'
    rw [neg_neg] at hmem
    apply hne
    rw [complexTraceForm_comm]
    exact hw ⟨_, hmem⟩
  · intro v w
    exact R.complexTraceForm_complexAdjoint _ _ _

/-- `ξ_{−α}(h) = ξ_α(h)⁻¹` on the Cartan subgroup of a `†`-stable `𝔥`. -/
theorem cartanRootCharacter_neg (h𝔥 : ∀ Y ∈ 𝔥, R.daggerLie Y ∈ 𝔥) (α : 𝔥 →ₗ[ℝ] ℂ)
    (h : R.cartanSubgroup 𝔥) :
    R.cartanRootCharacter 𝔥 (-α) h = (R.cartanRootCharacter 𝔥 α h)⁻¹ :=
  eq_inv_of_mul_eq_one_right (cartanRootCharacter_mul_neg h𝔥 α h)

end RealReductiveGroup

end Langlands.RealReductive
