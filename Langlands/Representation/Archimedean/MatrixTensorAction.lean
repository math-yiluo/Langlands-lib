import Langlands.Analysis.Meromorphic.PiOperatorAssembly
import Langlands.Representation.Archimedean.SmoothVectors
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity

/-! # Tensor products of an action with a finite-dimensional matrix action

See the paired Markdown.
-/

noncomputable section

open scoped InnerProductSpace Matrix Kronecker
open MeasureTheory

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Analysis.Meromorphic (piAssemble piInclude)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "H" => PiLp 2 (fun _ : ι => E)

omit [Fintype ι] in
private theorem piInclude_apply (a : ι) (v : E) (i : ι) :
    (piInclude (Fib := fun _ : ι => E) a v) i = (Pi.single a v : ι → E) i :=
  rfl

/-- The operator `a ⊗ T` on `ι`-tuples: `(a ⊗ T) x` has `i`-th coordinate
`∑ j, a i j • T (x j)`. -/
def indexedMatrixTensorOperator (a : Matrix ι ι ℂ) (T : E →L[ℂ] E) : H →L[ℂ] H :=
  piAssemble fun i => ∑ j, a i j • T.comp (PiLp.proj 2 (fun _ : ι => E) j)

omit [DecidableEq ι] in
@[simp]
theorem indexedMatrixTensorOperator_apply (a : Matrix ι ι ℂ) (T : E →L[ℂ] E) (x : H) (i : ι) :
    indexedMatrixTensorOperator a T x i = ∑ j, a i j • T (x j) := by
  simp [indexedMatrixTensorOperator]

theorem indexedMatrixTensorOperator_one :
    indexedMatrixTensorOperator (1 : Matrix ι ι ℂ) (1 : E →L[ℂ] E) = 1 := by
  ext x i
  simp [Matrix.one_apply, ite_smul]

omit [DecidableEq ι] in
theorem indexedMatrixTensorOperator_mul (a b : Matrix ι ι ℂ) (S T : E →L[ℂ] E) :
    indexedMatrixTensorOperator (a * b) (S * T) =
      indexedMatrixTensorOperator a S * indexedMatrixTensorOperator b T := by
  ext x i
  simp only [mul_apply_eq_comp, indexedMatrixTensorOperator_apply, Matrix.mul_apply, map_sum,
    map_smul, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

omit [DecidableEq ι] in
theorem indexedMatrixTensorOperator_add_left (a b : Matrix ι ι ℂ) (T : E →L[ℂ] E) :
    indexedMatrixTensorOperator (a + b) T = indexedMatrixTensorOperator a T + indexedMatrixTensorOperator b T := by
  ext x i
  simp [add_smul, Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem indexedMatrixTensorOperator_smul_left (c : ℂ) (a : Matrix ι ι ℂ) (T : E →L[ℂ] E) :
    indexedMatrixTensorOperator (c • a) T = c • indexedMatrixTensorOperator a T := by
  ext x i
  simp [smul_smul, Finset.smul_sum]

omit [DecidableEq ι] in
theorem indexedMatrixTensorOperator_zero_left (T : E →L[ℂ] E) :
    indexedMatrixTensorOperator (0 : Matrix ι ι ℂ) T = 0 := by
  ext x i
  simp

/-- A matrix unit tensored with the identity moves one coordinate to another. -/
theorem indexedMatrixTensorOperator_single_one (a b : ι) (x : H) :
    indexedMatrixTensorOperator (Matrix.single a b (1 : ℂ)) 1 x = piInclude a (x b) := by
  ext i
  rw [indexedMatrixTensorOperator_apply, piInclude_apply]
  by_cases h : i = a
  · subst i
    simp [Matrix.single_apply]
  · have h' : a ≠ i := fun e => h e.symm
    simp [h, h']

theorem indexedMatrixTensorOperator_one_left_piInclude (T : E →L[ℂ] E) (a : ι) (v : E) :
    indexedMatrixTensorOperator 1 T (piInclude a v) = piInclude a (T v) := by
  ext i
  rw [indexedMatrixTensorOperator_apply, piInclude_apply]
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true, piInclude_apply]
  by_cases h : i = a
  · subst i
    simp
  · simp [h]

/-- A unitary matrix tensored with an isometric operator preserves inner products. -/
theorem inner_indexedMatrixTensorOperator (a : Matrix ι ι ℂ) (ha : a ∈ Matrix.unitaryGroup ι ℂ)
    (T : E →L[ℂ] E) (hT : ∀ x y, ⟪T x, T y⟫_ℂ = ⟪x, y⟫_ℂ) (x y : H) :
    ⟪indexedMatrixTensorOperator a T x, indexedMatrixTensorOperator a T y⟫_ℂ = ⟪x, y⟫_ℂ := by
  have hu (j k : ι) : ∑ i, starRingEnd ℂ (a i j) * a i k = if j = k then 1 else 0 := by
    have h := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp ha) j) k
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_apply] using h
  calc ⟪indexedMatrixTensorOperator a T x, indexedMatrixTensorOperator a T y⟫_ℂ
      = ∑ i, ∑ j, ∑ k, starRingEnd ℂ (a i j) * (a i k * ⟪x j, y k⟫_ℂ) := by
        rw [PiLp.inner_apply]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [indexedMatrixTensorOperator_apply, indexedMatrixTensorOperator_apply, sum_inner]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [inner_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [inner_smul_left, inner_smul_right, hT]
    _ = ∑ j, ∑ k, (∑ i, starRingEnd ℂ (a i j) * a i k) * ⟪x j, y k⟫_ℂ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ => by ring
    _ = ⟪x, y⟫_ℂ := by
        rw [PiLp.inner_apply]
        simp [hu, ite_mul]

variable {G : Type*} [Group G]

/-- The tensor product `g ↦ σ(g) ⊗ π(g)` of a matrix action and an action on `E`, on the
`ℓ²` space of `ι`-tuples. -/
def matrixTensorAction (σ : G →* Matrix ι ι ℂ) (π : G →* (E →L[ℂ] E)) : G →* (H →L[ℂ] H) where
  toFun g := indexedMatrixTensorOperator (σ g) (π g)
  map_one' := by rw [map_one, map_one, indexedMatrixTensorOperator_one]
  map_mul' g h := by rw [map_mul, map_mul, indexedMatrixTensorOperator_mul]

variable (σ : G →* Matrix ι ι ℂ) (π : G →* (E →L[ℂ] E))

theorem matrixTensorAction_apply (g : G) (x : H) (i : ι) :
    matrixTensorAction σ π g x i = ∑ j, σ g i j • π g (x j) :=
  indexedMatrixTensorOperator_apply _ _ _ _

/-- On an element acting by scalars in both factors the tensor product acts by the product
of the scalars. -/
theorem matrixTensorAction_scalar (g : G) (a b : ℂ) (hσ : σ g = a • 1)
    (hπ : ∀ v, π g v = b • v) (x : H) :
    matrixTensorAction σ π g x = (a * b) • x := by
  ext i
  simp [matrixTensorAction_apply, hσ, hπ, Matrix.one_apply, ite_smul, smul_smul]

theorem inner_matrixTensorAction (hσ : ∀ g, σ g ∈ Matrix.unitaryGroup ι ℂ)
    (hπ : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) (g : G) (x y : H) :
    ⟪matrixTensorAction σ π g x, matrixTensorAction σ π g y⟫_ℂ = ⟪x, y⟫_ℂ :=
  inner_indexedMatrixTensorOperator _ (hσ g) _ (hπ g) x y

theorem continuous_matrixTensorAction [TopologicalSpace G] (hσ : Continuous σ)
    (hπ : Continuous fun p : G × E => π p.1 p.2) :
    Continuous fun p : G × H => matrixTensorAction σ π p.1 p.2 := by
  refine continuous_induced_rng.2 (continuous_pi fun i => ?_)
  change Continuous fun p : G × H => matrixTensorAction σ π p.1 p.2 i
  simp only [matrixTensorAction_apply]
  refine continuous_finsetSum _ fun j _ => Continuous.smul ?_ ?_
  · exact (continuous_apply j).comp ((continuous_apply i).comp (hσ.comp continuous_fst))
  · exact hπ.comp (continuous_fst.prodMk ((PiLp.continuous_apply 2 _ j).comp continuous_snd))

/-- Topological irreducibility of a tensor product. The matrix action spans all matrices,
and each factor can be realized on its own: every `σ g` is `σ g'` for some `g'` acting
trivially in the second factor, and every `π g` is `π g'` for some `g'` acting trivially in
the first factor. -/
theorem isTopologicallyIrreducible_matrixTensorAction [Nonempty ι]
    (hspan : Submodule.span ℂ (Set.range σ) = ⊤)
    (hσ : ∀ g, ∃ g', π g' = 1 ∧ σ g' = σ g)
    (hπ : ∀ g, ∃ g', σ g' = 1 ∧ π g' = π g)
    (hirr : IsTopologicallyIrreducible π) :
    IsTopologicallyIrreducible (matrixTensorAction σ π) := by
  obtain ⟨hnt, hirr⟩ := hirr
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨?_, fun W hW hinv => ?_⟩
  · obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨⟨piInclude i₀ v, 0, fun h => hv ?_⟩⟩
    have := congrArg (fun x : H => x i₀) h
    simpa [piInclude_apply] using this
  have hmat : ∀ a : Matrix ι ι ℂ, ∀ x ∈ W, indexedMatrixTensorOperator a 1 x ∈ W := by
    intro a
    have ha : a ∈ Submodule.span ℂ (Set.range σ) := hspan ▸ Submodule.mem_top
    induction ha using Submodule.span_induction with
    | mem b hb =>
      obtain ⟨g, rfl⟩ := hb
      obtain ⟨g', h1, h2⟩ := hσ g
      intro x hx
      have h := hinv g' x hx
      change indexedMatrixTensorOperator (σ g') (π g') x ∈ W at h
      rwa [h1, h2] at h
    | zero =>
      intro x _
      rw [indexedMatrixTensorOperator_zero_left]
      exact W.zero_mem
    | add b c _ _ hb hc =>
      intro x hx
      rw [indexedMatrixTensorOperator_add_left]
      exact W.add_mem (hb x hx) (hc x hx)
    | smul c b _ hb =>
      intro x hx
      rw [indexedMatrixTensorOperator_smul_left]
      exact W.smul_mem c (hb x hx)
  have hπW : ∀ g, ∀ x ∈ W, indexedMatrixTensorOperator 1 (π g) x ∈ W := by
    intro g x hx
    obtain ⟨g', h1, h2⟩ := hπ g
    have h := hinv g' x hx
    change indexedMatrixTensorOperator (σ g') (π g') x ∈ W at h
    rwa [h1, h2] at h
  let W₀ : Submodule ℂ E := W.comap (piInclude (Fib := fun _ : ι => E) i₀).toLinearMap
  have hW₀ : IsClosed (W₀ : Set E) := hW.preimage (piInclude i₀).continuous
  have hinv₀ : ∀ g, ∀ v ∈ W₀, π g v ∈ W₀ := by
    intro g v hv
    change piInclude i₀ (π g v) ∈ W
    rw [← indexedMatrixTensorOperator_one_left_piInclude]
    exact hπW g _ hv
  rcases hirr W₀ hW₀ hinv₀ with h | h
  · left
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    ext j
    have hj : x j ∈ W₀ := by
      change piInclude i₀ (x j) ∈ W
      rw [← indexedMatrixTensorOperator_single_one]
      exact hmat _ x hx
    rw [h, Submodule.mem_bot] at hj
    simpa using hj
  · right
    rw [eq_top_iff]
    intro x _
    have hx : x = ∑ j, piInclude j (x j) := by
      ext i
      simp only [WithLp.ofLp_sum, Finset.sum_apply, piInclude_apply]
      simp [Pi.single_apply]
    rw [hx]
    refine W.sum_mem fun j _ => ?_
    have h0 : x j ∈ W₀ := h ▸ Submodule.mem_top
    have h0' : piInclude i₀ (x j) ∈ W := h0
    have h1 := hmat (Matrix.single j i₀ 1) (piInclude i₀ (x j)) h0'
    rwa [indexedMatrixTensorOperator_single_one, piInclude_apply, Pi.single_eq_same] at h1

/-- All coefficients of the tensor product are square-integrable when those of `π` are and
`σ` is continuous with unitary values. -/
theorem memLp_matrixTensorAction_coeff [TopologicalSpace G] [MeasurableSpace G]
    [OpensMeasurableSpace G] (μ : Measure G) (hσc : Continuous σ)
    (hσ : ∀ g, σ g ∈ Matrix.unitaryGroup ι ℂ)
    (hπ : ∀ x y : E, MemLp (fun g => ⟪x, π g y⟫_ℂ) 2 μ) (x y : H) :
    MemLp (fun g => ⟪x, matrixTensorAction σ π g y⟫_ℂ) 2 μ := by
  have hfun : (fun g => ⟪x, matrixTensorAction σ π g y⟫_ℂ) =
      fun g => ∑ i, ∑ j, σ g i j * ⟪x i, π g (y j)⟫_ℂ := by
    funext g
    simp [PiLp.inner_apply, matrixTensorAction_apply, inner_sum, inner_smul_right]
  rw [hfun]
  refine memLp_finsetSum _ fun i _ => memLp_finsetSum _ fun j _ => ?_
  refine MemLp.of_le_mul (c := 1) (hπ (x i) (y j)) ?_
    (Filter.Eventually.of_forall fun g => ?_)
  · exact ((continuous_apply j).comp ((continuous_apply i).comp hσc)).aestronglyMeasurable.mul
      (hπ (x i) (y j)).aestronglyMeasurable
  · rw [norm_mul, one_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (entry_norm_bound_of_unitary (hσ g) i j)

section Admissible

variable {K : Type*} [Group K]

/-- The Kronecker product of the contragredient `k ↦ σ(k⁻¹)ᵀ` of a matrix action with a
second matrix action. -/
def contragredientKronecker (σ : K →* Matrix ι ι ℂ) {d : ℕ}
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) : K →* Matrix (ι × Fin d) (ι × Fin d) ℂ where
  toFun k := (σ k⁻¹)ᵀ ⊗ₖ τ k
  map_one' := by simp
  map_mul' k l := by
    rw [mul_inv_rev, map_mul, map_mul, Matrix.transpose_mul, Matrix.mul_kronecker_mul]

/-- The contragredient Kronecker product in the coordinates `Fin m`, for an enumeration `e`
of `ι × Fin d`. -/
def contragredientKroneckerFin (σ : K →* Matrix ι ι ℂ) {d m : ℕ}
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) (e : ι × Fin d ≃ Fin m) :
    K →* Matrix (Fin m) (Fin m) ℂ :=
  (Matrix.reindexAlgEquiv ℂ ℂ e).toAlgHom.toRingHom.toMonoidHom.comp
    (contragredientKronecker σ τ)

private theorem contragredientKroneckerFin_mulVec (σ : K →* Matrix ι ι ℂ) {d m : ℕ}
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) (e : ι × Fin d ≃ Fin m) (k : K) (y : Fin m → ℂ)
    (a : ι) :
    (fun j => (contragredientKroneckerFin σ τ e k *ᵥ y) (e (a, j))) =
      ∑ b, σ k⁻¹ b a • (τ k *ᵥ fun l => y (e (b, l))) := by
  have hentry (p q : Fin m) : contragredientKroneckerFin σ τ e k p q =
      σ k⁻¹ (e.symm q).1 (e.symm p).1 * τ k (e.symm p).2 (e.symm q).2 := rfl
  funext j
  simp only [Matrix.mulVec, dotProduct, hentry, Equiv.symm_apply_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  rw [← e.sum_comp]
  simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun l _ => by ring

private theorem continuous_inv_map_of_unitary [TopologicalSpace K] (σ : K →* Matrix ι ι ℂ)
    (hσ : Continuous σ) (hσu : ∀ k, σ k ∈ Matrix.unitaryGroup ι ℂ) :
    Continuous fun k => σ k⁻¹ := by
  have hinv : (fun k => σ k⁻¹) = fun k => star (σ k) := by
    funext k
    have h1 : σ k⁻¹ * σ k = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    calc σ k⁻¹ = σ k⁻¹ * (σ k * star (σ k)) := by
          rw [Matrix.mem_unitaryGroup_iff.mp (hσu k), mul_one]
      _ = star (σ k) := by rw [← mul_assoc, h1, one_mul]
  rw [hinv]
  exact hσ.matrix_conjTranspose

theorem continuous_contragredientKroneckerFin_of_continuous_inv [TopologicalSpace K]
    (σ : K →* Matrix ι ι ℂ) {d m : ℕ}
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) (e : ι × Fin d ≃ Fin m)
    (hσInv : Continuous fun k => σ k⁻¹) (hτ : Continuous τ) :
    Continuous (contragredientKroneckerFin σ τ e) := by
  refine continuous_pi fun p => continuous_pi fun q => ?_
  change Continuous fun k => σ k⁻¹ (e.symm q).1 (e.symm p).1 * τ k (e.symm p).2 (e.symm q).2
  exact ((continuous_apply _).comp ((continuous_apply _).comp hσInv)).mul
    ((continuous_apply _).comp ((continuous_apply _).comp hτ))

theorem continuous_contragredientKroneckerFin [TopologicalSpace K] (σ : K →* Matrix ι ι ℂ)
    {d m : ℕ} (τ : K →* Matrix (Fin d) (Fin d) ℂ) (e : ι × Fin d ≃ Fin m)
    (hσ : Continuous σ) (hσu : ∀ k, σ k ∈ Matrix.unitaryGroup ι ℂ) (hτ : Continuous τ) :
    Continuous (contragredientKroneckerFin σ τ e) :=
  continuous_contragredientKroneckerFin_of_continuous_inv σ τ e
    (continuous_inv_map_of_unitary σ hσ hσu) hτ

end Admissible

section AdmissibleAction

variable [TopologicalSpace G]

omit [DecidableEq ι] in
/-- The coordinates of an intertwiner into the tensor product, reassembled as a map from
`ι × Fin d`-tuples, enumerated by `e`, into `E`. -/
def tensorIntertwinerMap {d m : ℕ} (e : ι × Fin d ≃ Fin m) :
    ((Fin d → ℂ) →ₗ[ℂ] H) →ₗ[ℂ] ((Fin m → ℂ) →ₗ[ℂ] E) where
  toFun T := ∑ a, (PiLp.proj 2 (fun _ : ι => E) a).toLinearMap ∘ₗ T ∘ₗ
    LinearMap.funLeft ℂ ℂ (fun j => e (a, j))
  map_add' S T := by
    simp only [LinearMap.add_comp, LinearMap.comp_add, Finset.sum_add_distrib]
  map_smul' c T := by
    simp only [LinearMap.smul_comp, LinearMap.comp_smul, Finset.smul_sum, RingHom.id_apply]

omit [DecidableEq ι] in
theorem tensorIntertwinerMap_apply {d m : ℕ} (e : ι × Fin d ≃ Fin m)
    (T : (Fin d → ℂ) →ₗ[ℂ] H) (y : Fin m → ℂ) :
    tensorIntertwinerMap e T y = ∑ a, T (fun j => y (e (a, j))) a := by
  simp [tensorIntertwinerMap, LinearMap.sum_apply]
  rfl

omit [DecidableEq ι] in
theorem tensorIntertwinerMap_injective {d m : ℕ} (e : ι × Fin d ≃ Fin m) :
    Function.Injective (tensorIntertwinerMap (E := E) e) := by
  classical
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro T hT
  refine LinearMap.ext fun x => PiLp.ext fun a => ?_
  let y : Fin m → ℂ := fun q => if (e.symm q).1 = a then x (e.symm q).2 else 0
  have hz (b : ι) : (fun j => y (e (b, j))) = if b = a then x else 0 := by
    funext j
    by_cases hb : b = a
    · simp [y, hb]
    · simp [y, hb]
  have h := LinearMap.congr_fun hT y
  rw [tensorIntertwinerMap_apply, LinearMap.zero_apply] at h
  simp only [hz, apply_ite T, map_zero] at h
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)] at h
  simpa using h

/-- Moving the finite matrix factor to the source by its contragredient embeds
the compact intertwiner space into one for the original action. -/
def tensorIntertwinerEmbedding (K : Subgroup G) {d m : ℕ}
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) (e : ι × Fin d ≃ Fin m) :
    intertwiners (matrixTensorAction σ π) K d τ →ₗ[ℂ]
      intertwiners π K m (contragredientKroneckerFin (σ.comp K.subtype) τ e) := by
  let σK : K →* Matrix ι ι ℂ := σ.comp K.subtype
  let τ' := contragredientKroneckerFin σK τ e
  have hmaps : ∀ T ∈ intertwiners (matrixTensorAction σ π) K d τ,
      tensorIntertwinerMap e T ∈ intertwiners π K _ τ' := by
    intro T hT k y
    have hT' (x : Fin d → ℂ) : T (τ k *ᵥ x) = matrixTensorAction σ π (k : G) (T x) := hT k x
    rw [tensorIntertwinerMap_apply, tensorIntertwinerMap_apply, map_sum]
    calc ∑ a, (T fun j => (τ' k *ᵥ y) (e (a, j))) a
        = ∑ a, (∑ b, σK k⁻¹ b a • matrixTensorAction σ π (k : G)
            (T fun l => y (e (b, l)))) a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          refine (congrArg (fun v => (T v) a)
            (contragredientKroneckerFin_mulVec σK τ e k y a)).trans ?_
          rw [map_sum]
          simp only [map_smul, hT']
      _ = ∑ a, ∑ b, σ ((k : G)⁻¹) b a • ∑ c, σ (k : G) a c •
            π (k : G) ((T fun l => y (e (b, l))) c) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply,
            matrixTensorAction_apply]
          rfl
      _ = ∑ b, ∑ c, (∑ a, σ ((k : G)⁻¹) b a * σ (k : G) a c) •
            π (k : G) ((T fun l => y (e (b, l))) c) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          simp only [Finset.sum_smul]
      _ = ∑ b, π (k : G) ((T fun l => y (e (b, l))) b) := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [← Matrix.mul_apply, ← map_mul, inv_mul_cancel, map_one, Matrix.one_apply,
            ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact
    ((tensorIntertwinerMap e).comp (intertwiners (matrixTensorAction σ π) K d τ).subtype).codRestrict
      _ (fun T => hmaps T T.2)

theorem tensorIntertwinerEmbedding_injective (K : Subgroup G) {d m : ℕ}
    (τ : K →* Matrix (Fin d) (Fin d) ℂ) (e : ι × Fin d ≃ Fin m) :
    Function.Injective (tensorIntertwinerEmbedding σ π K τ e) :=
  fun _ _ h =>
    Subtype.ext (tensorIntertwinerMap_injective e (congrArg Subtype.val h))

/-- Admissibility passes to the tensor product if the contragredient matrix action on
the subgroup is continuous. -/
theorem isAdmissible_matrixTensorAction_of_continuous_inv (K : Subgroup G)
    (hσInv : Continuous fun k : K => σ (k⁻¹ : K)) (hadm : IsAdmissible π K) :
    IsAdmissible (matrixTensorAction σ π) K := by
  intro d τ hτ
  let e : ι × Fin d ≃ Fin (Fintype.card ι * d) :=
    (Fintype.equivFin _).trans (finCongr (by simp))
  have h := continuous_contragredientKroneckerFin_of_continuous_inv
    (σ.comp K.subtype) τ e hσInv hτ
  letI := hadm _ _ h
  exact FiniteDimensional.of_injective _ (tensorIntertwinerEmbedding_injective σ π K τ e)

/-- Admissibility passes to the tensor product with a continuous unitary matrix action. -/
theorem isAdmissible_matrixTensorAction (K : Subgroup G) (hσ : Continuous σ)
    (hσu : ∀ g, σ g ∈ Matrix.unitaryGroup ι ℂ) (hadm : IsAdmissible π K) :
    IsAdmissible (matrixTensorAction σ π) K :=
  isAdmissible_matrixTensorAction_of_continuous_inv σ π K
    ((continuous_inv_map_of_unitary σ hσ hσu).comp continuous_subtype_val) hadm

end AdmissibleAction

end Langlands.Archimedean
