import Langlands.Representation.Archimedean.Kostant.Center
import Langlands.Representation.RealReductive.KFiniteLaplacian
import Langlands.Representation.RealReductive.AnalyticMatrixCoefficientStatement

/-!
# The Casimir element of a linear real reductive group

For `R : RealReductiveGroup 𝔸 G` let `Y` be a basis of `𝔤 = R.lieAlgebra` orthonormal for the
positive trace form `R.lieTraceForm` and adapted to the Cartan decomposition `𝔤 = 𝔨₀ ⊕ 𝔭`: every
`Yₐ` satisfies `Yₐ† = sₐ Yₐ` with `sₐ = -1` (so `Yₐ ∈ 𝔨₀`) or `sₐ = 1` (so `Yₐ ∈ 𝔭`). Such bases
exist (`exists_adapted_orthonormal_basis`). The element
`C = ∑ₐ sₐ (1 ⊗ Yₐ)²` of the universal enveloping algebra `U(𝔤_ℂ)` lies in its centre
(`casimir_mem_envelopingCenter`): the form `β(x, y) = Tr(L_{x y}) + Tr(L_{y† x†})` on `𝔸` is
invariant under commutators and agrees with `sₐ ⟨Yₐ, ·⟩` on `Yₐ`, which makes the matrix of
`ad X` in the basis antisymmetric after the signs `sₐ` are inserted. For a representation
`dπ` of `𝔤_ℂ`, the sum of squares `Δ = ∑ₐ dπ(1 ⊗ Yₐ)²` of `KFiniteLaplacian` is
`dπ(C) + ∑ₐ (1 - sₐ) dπ(1 ⊗ Yₐ)²`, that is `dπ(C) + 2 ∑_{Yₐ ∈ 𝔨₀} dπ(1 ⊗ Yₐ)²`
(`laplacian_eq_lift_casimir_add`).

Since `β(Yₐ, Y_b) = sₐ` for `a = b` and `0` otherwise, the `β`-dual basis of `Y` is `sₐ Yₐ`, and
`C` is the Casimir element `∑ₐ Yₐ Yᵃ` of `β`. Wallach (1988, 3.4.9, printed p. 85) uses the
elliptic operator `C - 2 C_K` formed from the Casimir operators of `𝔤` and `𝔨`;
`laplacian_eq_lift_casimir_add` is the corresponding identity for the operator `Δ` used here.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open scoped TensorProduct
open Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

section Center

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- A sum of symmetrized products vanishes when its coefficient matrix is antisymmetric after
weighting: if `εᵢ aⱼᵢ + εⱼ aᵢⱼ = 0` for all `i, j`, then
`∑ᵢ εᵢ ((∑ⱼ aⱼᵢ Dⱼ) Dᵢ + Dᵢ (∑ⱼ aⱼᵢ Dⱼ)) = 0`. -/
theorem sum_smul_symm_mul_eq_zero {E : Type*} [Ring E] [Algebra ℂ E] {N : ℕ} (D : Fin N → E)
    (ε : Fin N → ℂ) (a : Fin N → Fin N → ℂ) (h : ∀ i j, ε i * a j i + ε j * a i j = 0) :
    ∑ i, ε i • ((∑ j, a j i • D j) * D i + D i * (∑ j, a j i • D j)) = 0 := by
  have h1 : ∀ i, ε i • ((∑ j, a j i • D j) * D i + D i * (∑ j, a j i • D j)) =
      ∑ j, (ε i * a j i) • (D j * D i + D i * D j) := by
    intro i
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_add_distrib, Finset.smul_sum, smul_add, smul_smul]
  simp only [h1]
  set S := ∑ i, ∑ j, (ε i * a j i) • (D j * D i + D i * D j) with hS
  have h2 : S = ∑ i, ∑ j, (ε j * a i j) • (D j * D i + D i * D j) := by
    rw [hS, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [add_comm]
  have h3 : S + S = 0 := by
    calc S + S = ∑ i, ∑ j, (ε i * a j i + ε j * a i j) • (D j * D i + D i * D j) := by
          nth_rewrite 2 [h2]
          rw [hS, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [add_smul]
      _ = 0 := by simp [h]
  have h4 : S = (2 : ℂ)⁻¹ • (S + S) := by
    rw [← two_smul ℂ S, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [h4, h3, smul_zero]

end Center

section TraceForm

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸]

/-- The regular trace is a trace: `Tr(L_{x y}) = Tr(L_{y x})`. -/
theorem regularTrace_mul_swap (x y : 𝔸) : regularTrace 𝔸 (x * y) = regularTrace 𝔸 (y * x) := by
  change LinearMap.trace ℝ 𝔸 (Algebra.lmul ℝ 𝔸 (x * y)) =
    LinearMap.trace ℝ 𝔸 (Algebra.lmul ℝ 𝔸 (y * x))
  rw [map_mul (Algebra.lmul ℝ 𝔸), map_mul (Algebra.lmul ℝ 𝔸), LinearMap.trace_mul_comm]

/-- The form `β(x, y) = Tr(L_{x y}) + Tr(L_{σ(y) σ(x)})` of an involution `σ` of `𝔸`. -/
def involutionInvariantForm (σ : AlgebraInvolution ℝ 𝔸) (x y : 𝔸) : ℝ :=
  regularTrace 𝔸 (x * y) + regularTrace 𝔸 (σ y * σ x)

/-- `β` is symmetric. -/
theorem involutionInvariantForm_comm (σ : AlgebraInvolution ℝ 𝔸) (x y : 𝔸) :
    involutionInvariantForm σ x y = involutionInvariantForm σ y x := by
  simp only [involutionInvariantForm]
  rw [regularTrace_mul_swap x y, regularTrace_mul_swap (σ y) (σ x)]

/-- **`β` is invariant under commutators**: `β([x, u], v) = -β(u, [x, v])`. -/
theorem involutionInvariantForm_commutator (σ : AlgebraInvolution ℝ 𝔸) (x u v : 𝔸) :
    involutionInvariantForm σ (x * u - u * x) v = -involutionInvariantForm σ u (x * v - v * x) := by
  have h1 : regularTrace 𝔸 (x * (u * v)) = regularTrace 𝔸 (u * (v * x)) := by
    rw [regularTrace_mul_swap, mul_assoc]
  have h2 : regularTrace 𝔸 (σ v * (σ u * σ x)) = regularTrace 𝔸 (σ x * (σ v * σ u)) := by
    rw [← mul_assoc, regularTrace_mul_swap]
  simp only [involutionInvariantForm, AlgebraInvolution.apply_mul,
    mul_sub, sub_mul, mul_assoc, map_sub]
  linarith [h1, h2]

/-- On an eigenvector `σ y = s y` with `s² = 1`, the symmetrized trace form is `s β`:
`involutionTraceForm σ y w = s β(y, w)`. -/
theorem involutionTraceForm_eq_mul_invariantForm (σ : AlgebraInvolution ℝ 𝔸) {y : 𝔸} {s : ℝ}
    (hs : s * s = 1) (hy : σ y = s • y) (w : 𝔸) :
    involutionTraceForm σ y w = s * involutionInvariantForm σ y w := by
  rw [involutionTraceForm_apply, involutionInvariantForm, hy, smul_mul_assoc, mul_smul_comm,
    map_smul, map_smul, smul_eq_mul, smul_eq_mul, mul_add, ← mul_assoc, hs, one_mul]

end TraceForm

namespace RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- `𝔨₀` and `𝔭` are orthogonal for the trace form: `⟨W, Z⟩ = Tr(L_{-W Z}) + Tr(L_{Z W}) = 0`. -/
theorem lieTraceForm_eq_zero_of_mem {W Z : R.lieAlgebra} (hW : W ∈ R.realKAlgebra)
    (hZ : Z ∈ R.pSpace) : R.lieTraceForm W Z = 0 := by
  rw [R.mem_realKAlgebra] at hW
  rw [R.mem_pSpace] at hZ
  simp only [lieTraceForm, involutionTraceForm_apply, hW, hZ, neg_mul, map_neg]
  rw [regularTrace_mul_swap]
  ring

/-- **An orthonormal basis adapted to the Cartan decomposition.** There is a basis `Y` of `𝔤`,
orthonormal for `lieTraceForm`, and signs `s` such that each `Yₐ` lies in `𝔭` with `sₐ = 1` or
in `𝔨₀` with `sₐ = -1`. -/
theorem exists_adapted_orthonormal_basis :
    ∃ (N : ℕ) (Y : Module.Basis (Fin N) ℝ R.lieAlgebra) (s : Fin N → ℝ),
      (∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0) ∧
      ∀ a, (s a = 1 ∧ Y a ∈ R.pSpace) ∨ (s a = -1 ∧ Y a ∈ R.realKAlgebra) := by
  let B := involutionTraceForm R.dagger
  have hpos (X : R.lieAlgebra) (hX : X ≠ 0) : 0 < B (X : 𝔸) X :=
    involutionTraceForm_self_pos R.dagger_isPositive (by
      intro h
      exact hX (Subtype.ext h))
  let core : InnerProductSpace.Core ℝ R.lieAlgebra :=
    { inner := fun X Y => B (X : 𝔸) Y
      conj_inner_symm := fun X Y => involutionTraceForm_comm R.dagger Y X
      re_inner_nonneg := fun X => by
        by_cases hX : X = 0
        · subst X
          change 0 ≤ B 0 0
          simp
        · exact (hpos X hX).le
      add_left := fun X Y Z => by
        change B ((X : 𝔸) + Y) Z = B X Z + B Y Z
        rw [map_add, LinearMap.add_apply]
      smul_left := fun X Y r => by
        change B (r • (X : 𝔸)) Y = r * B X Y
        rw [map_smul, LinearMap.smul_apply, smul_eq_mul]
      definite := fun X hX => by
        by_contra h
        exact (hpos X h).ne' hX }
  let := core.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (show PreInnerProductSpace.Core ℝ R.lieAlgebra from inferInstance)
  have hinner : ∀ X Y : R.lieAlgebra, (inner ℝ X Y : ℝ) = R.lieTraceForm X Y := fun _ _ => rfl
  let K : Submodule ℝ R.lieAlgebra := R.realKAlgebra.toSubmodule
  let P : Submodule ℝ R.lieAlgebra := R.pSpace
  let bK := stdOrthonormalBasis ℝ K
  let bP := stdOrthonormalBasis ℝ P
  have hK : ∀ i i', R.lieTraceForm (bK i : R.lieAlgebra) (bK i') = if i = i' then 1 else 0 :=
    fun i i' => by
      rw [← hinner, ← Submodule.coe_inner]
      exact orthonormal_iff_ite.mp bK.orthonormal i i'
  have hP : ∀ j j', R.lieTraceForm (bP j : R.lieAlgebra) (bP j') = if j = j' then 1 else 0 :=
    fun j j' => by
      rw [← hinner, ← Submodule.coe_inner]
      exact orthonormal_iff_ite.mp bP.orthonormal j j'
  let b₀ : Module.Basis (Fin (Module.finrank ℝ K) ⊕ Fin (Module.finrank ℝ P)) ℝ R.lieAlgebra :=
    (bK.toBasis.prod bP.toBasis).map
      (Submodule.prodEquivOfIsCompl K P R.isCompl_realKAlgebra_pSpace)
  have hb₀l : ∀ i, b₀ (Sum.inl i) = (bK i : R.lieAlgebra) := fun i => by
    simp [b₀, Submodule.coe_prodEquivOfIsCompl']
  have hb₀r : ∀ j, b₀ (Sum.inr j) = (bP j : R.lieAlgebra) := fun j => by
    simp [b₀, Submodule.coe_prodEquivOfIsCompl']
  let s₀ : Fin (Module.finrank ℝ K) ⊕ Fin (Module.finrank ℝ P) → ℝ :=
    Sum.elim (fun _ => -1) (fun _ => 1)
  have horth : ∀ x y, R.lieTraceForm (b₀ x) (b₀ y) = if x = y then 1 else 0 := by
    rintro (i | j) (i' | j')
    · rw [hb₀l, hb₀l, hK]
      simp
    · rw [hb₀l, hb₀r]
      simp only [reduceCtorEq, ↓reduceIte]
      exact R.lieTraceForm_eq_zero_of_mem (bK i).2 (bP j').2
    · rw [hb₀r, hb₀l, lieTraceForm_comm]
      simp only [reduceCtorEq, ↓reduceIte]
      exact R.lieTraceForm_eq_zero_of_mem (bK i').2 (bP j).2
    · rw [hb₀r, hb₀r, hP]
      simp
  have hsign : ∀ x, (s₀ x = 1 ∧ b₀ x ∈ R.pSpace) ∨ (s₀ x = -1 ∧ b₀ x ∈ R.realKAlgebra) := by
    rintro (i | j)
    · right
      rw [hb₀l]
      exact ⟨rfl, (bK i).2⟩
    · left
      rw [hb₀r]
      exact ⟨rfl, (bP j).2⟩
  let e := finSumFinEquiv (m := Module.finrank ℝ K) (n := Module.finrank ℝ P)
  refine ⟨_, b₀.reindex e, fun a => s₀ (e.symm a), fun a b => ?_, fun a => ?_⟩
  · rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, horth]
    exact if_congr e.symm.injective.eq_iff rfl rfl
  · rw [Module.Basis.reindex_apply]
    exact hsign (e.symm a)

/-- The adapted signs describe `†` on the basis vectors: `Yₐ† = sₐ Yₐ`, and `sₐ² = 1`. -/
theorem dagger_eq_smul_of_adapted {N : ℕ} {Y : Fin N → R.lieAlgebra} {s : Fin N → ℝ}
    (hs : ∀ a, (s a = 1 ∧ Y a ∈ R.pSpace) ∨ (s a = -1 ∧ Y a ∈ R.realKAlgebra)) (a : Fin N) :
    R.dagger (Y a : 𝔸) = s a • (Y a : 𝔸) ∧ s a * s a = 1 := by
  rcases hs a with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [R.mem_pSpace] at h2
    rw [h1, h2, one_smul]
    exact ⟨rfl, one_mul 1⟩
  · rw [R.mem_realKAlgebra] at h2
    rw [h1, h2, neg_one_smul]
    exact ⟨rfl, by norm_num⟩

variable {R}

/-- **The matrix of `ad X` is antisymmetric after the signs are inserted.** If `Y` is
orthonormal for `lieTraceForm` with `Yₐ† = sₐ Yₐ` and `sₐ² = 1`, then the coefficients
`aⱼᵢ = ⟨Yⱼ, [X, Yᵢ]⟩` satisfy `sᵢ aⱼᵢ + sⱼ aᵢⱼ = 0`. -/
theorem sign_mul_lieTraceForm_antisymm {N : ℕ} {Y : Fin N → R.lieAlgebra} {s : Fin N → ℝ}
    (hdag : ∀ a, R.dagger (Y a : 𝔸) = s a • (Y a : 𝔸)) (hs : ∀ a, s a * s a = 1)
    (X : R.lieAlgebra) (i j : Fin N) :
    s i * R.lieTraceForm (Y j) ⁅X, Y i⁆ + s j * R.lieTraceForm (Y i) ⁅X, Y j⁆ = 0 := by
  have hc : ∀ a b : Fin N, ((⁅X, Y b⁆ : R.lieAlgebra) : 𝔸) = (X : 𝔸) * Y b - Y b * X :=
    fun _ _ => rfl
  simp only [lieTraceForm, hc j j, hc i i]
  rw [involutionTraceForm_eq_mul_invariantForm R.dagger (hs j) (hdag j),
    involutionTraceForm_eq_mul_invariantForm R.dagger (hs i) (hdag i)]
  have h := involutionInvariantForm_commutator R.dagger (X : 𝔸) (Y j) (Y i)
  rw [involutionInvariantForm_comm R.dagger ((X : 𝔸) * Y j - Y j * X)] at h
  rw [h]
  ring

variable (R)

/-- **The Casimir element** `C = ∑ₐ sₐ (1 ⊗ Yₐ)²` of `U(𝔤_ℂ)` attached to a family `Y` of
`𝔤` and signs `s`. -/
def casimir {N : ℕ} (Y : Fin N → R.lieAlgebra) (s : Fin N → ℝ) :
    UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra :=
  ∑ a, (s a : ℂ) • (UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] Y a) *
    UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] Y a))

variable {R}

/-- **The Casimir element is central.** If `Y` is a basis of `𝔤` orthonormal for
`lieTraceForm` with `Yₐ† = sₐ Yₐ` and `sₐ² = 1`, then `casimir Y s ∈ Z(𝔤_ℂ)`. -/
theorem casimir_mem_envelopingCenter {N : ℕ} {Y : Module.Basis (Fin N) ℝ R.lieAlgebra}
    (hY : ∀ a b, R.lieTraceForm (Y a) (Y b) = if a = b then 1 else 0) {s : Fin N → ℝ}
    (hdag : ∀ a, R.dagger (Y a : 𝔸) = s a • (Y a : 𝔸)) (hs : ∀ a, s a * s a = 1) :
    R.casimir Y s ∈ R.envelopingCenter := by
  let e : Fin N → UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra :=
    fun a => UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] Y a)
  have hCe : R.casimir Y s = ∑ a, (s a : ℂ) • (e a * e a) := rfl
  have hreal : ∀ X : R.lieAlgebra,
      UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) * R.casimir Y s =
        R.casimir Y s * UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) := by
    intro X
    set x := UniversalEnvelopingAlgebra.ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) with hx
    let c : Fin N → Fin N → ℝ := fun j i => R.lieTraceForm (Y j) ⁅X, Y i⁆
    have hcomm : ∀ i, x * e i - e i * x = ∑ j, (c j i : ℂ) • e j := by
      intro i
      rw [hx, ← LieRing.of_associative_ring_bracket, ← LieHom.map_lie,
        LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
      conv_lhs => rw [← Y.sum_repr ⁅X, Y i⁆]
      rw [TensorProduct.tmul_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [R.one_tmul_smul, map_smul, repr_eq_lieTraceForm hY]
    have hterm : ∀ i, x * (e i * e i) - e i * e i * x =
        (∑ j, (c j i : ℂ) • e j) * e i + e i * (∑ j, (c j i : ℂ) • e j) := by
      intro i
      rw [← hcomm i]
      noncomm_ring
    have key : x * R.casimir Y s - R.casimir Y s * x =
        ∑ i, (s i : ℂ) • ((∑ j, (c j i : ℂ) • e j) * e i + e i * (∑ j, (c j i : ℂ) • e j)) := by
      rw [hCe, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, smul_mul_assoc, ← smul_sub, hterm i]
    rw [← sub_eq_zero, key]
    refine sum_smul_symm_mul_eq_zero e (fun i => (s i : ℂ)) (fun j i => (c j i : ℂ))
      fun i j => ?_
    have h := sign_mul_lieTraceForm_antisymm hdag hs X i j
    exact_mod_cast h
  apply Langlands.Archimedean.Kostant.mem_center_of_commute ℂ _
  intro x
  induction x using TensorProduct.inductionOn with
  | tmul c X =>
    have hx : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [hx, map_smul, smul_mul_assoc, mul_smul_comm, hreal X]
  | add x y hx hy => rw [map_add, add_mul, mul_add, hx, hy]

/-- `dπ` of the Casimir element: `dπ(C) = ∑ₐ sₐ dπ(1 ⊗ Yₐ)²`. -/
theorem lift_casimir {V : Type w} [AddCommGroup V] [Module ℂ V]
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) {N : ℕ} (Y : Fin N → R.lieAlgebra)
    (s : Fin N → ℝ) :
    UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s) =
      ∑ a, (s a : ℂ) • (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y a) * dπ ((1 : ℂ) ⊗ₜ[ℝ] Y a)) := by
  simp only [casimir, map_sum, map_smul, map_mul, UniversalEnvelopingAlgebra.lift_ι_apply]

/-- **The Laplacian through the Casimir element**: `Δ = dπ(C) + ∑ₐ (1 - sₐ) dπ(1 ⊗ Yₐ)²`. -/
theorem laplacian_eq_lift_casimir_add {V : Type w} [AddCommGroup V] [Module ℂ V]
    (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) {N : ℕ} (Y : Fin N → R.lieAlgebra)
    (s : Fin N → ℝ) :
    R.laplacian dπ Y = UniversalEnvelopingAlgebra.lift ℂ dπ (R.casimir Y s) +
      ∑ a, ((1 - s a : ℝ) : ℂ) • (dπ ((1 : ℂ) ⊗ₜ[ℝ] Y a) * dπ ((1 : ℂ) ⊗ₜ[ℝ] Y a)) := by
  rw [lift_casimir, laplacian, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← add_smul]
  push_cast
  rw [add_sub_cancel, one_smul]

end RealReductiveGroup

end Langlands.RealReductive
