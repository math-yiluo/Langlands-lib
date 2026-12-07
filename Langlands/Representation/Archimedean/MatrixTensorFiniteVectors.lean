import Langlands.Representation.Archimedean.MatrixTensorAction
import Langlands.Representation.Archimedean.ContinuousFiniteVectorsGKModule
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Finite vectors and Lie actions of a tensor product with a matrix action

See the paired Markdown.
-/

noncomputable section

open scoped InnerProductSpace Matrix

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Analysis.Meromorphic (piInclude)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

section Coordinates

variable {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The operator of a matrix on `ι`-tuples of vectors: `(a f) i = ∑ j, a i j • f j`. -/
def matrixCoordOperator : Matrix ι ι ℂ →ₗ[ℂ] Module.End ℂ (ι → M) where
  toFun a :=
    { toFun := fun f i => ∑ j, a i j • f j
      map_add' := fun f g => by
        funext i
        simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        funext i
        simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_comm c] }
  map_add' a b := by
    refine LinearMap.ext fun f => funext fun i => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Pi.add_apply,
      Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c a := by
    refine LinearMap.ext fun f => funext fun i => ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Pi.smul_apply,
      Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum, smul_smul]

omit [DecidableEq ι] in
theorem matrixCoordOperator_apply (a : Matrix ι ι ℂ) (f : ι → M) (i : ι) :
    matrixCoordOperator a f i = ∑ j, a i j • f j :=
  rfl

omit [DecidableEq ι] in
theorem matrixCoordOperator_mul (a b : Matrix ι ι ℂ) :
    matrixCoordOperator (M := M) (a * b) = matrixCoordOperator a * matrixCoordOperator b := by
  refine LinearMap.ext fun f => funext fun i => ?_
  simp only [Module.End.mul_apply, matrixCoordOperator_apply, Matrix.mul_apply,
    Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

/-- An operator applied in every coordinate of an `ι`-tuple. -/
def coordwiseOperator : Module.End ℂ M →ₗ[ℂ] Module.End ℂ (ι → M) where
  toFun φ := LinearMap.pi fun i => φ ∘ₗ LinearMap.proj i
  map_add' _ _ := LinearMap.ext fun _ => funext fun _ => rfl
  map_smul' _ _ := LinearMap.ext fun _ => funext fun _ => rfl

omit [Fintype ι] [DecidableEq ι] in
theorem coordwiseOperator_apply (φ : Module.End ℂ M) (f : ι → M) (i : ι) :
    coordwiseOperator φ f i = φ (f i) :=
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem coordwiseOperator_mul (φ ψ : Module.End ℂ M) :
    coordwiseOperator (ι := ι) (φ * ψ) = coordwiseOperator φ * coordwiseOperator ψ :=
  LinearMap.ext fun _ => funext fun _ => rfl

omit [DecidableEq ι] in
theorem matrixCoordOperator_mul_coordwiseOperator (a : Matrix ι ι ℂ) (φ : Module.End ℂ M) :
    matrixCoordOperator a * coordwiseOperator φ = coordwiseOperator φ * matrixCoordOperator a := by
  refine LinearMap.ext fun f => funext fun i => ?_
  simp only [Module.End.mul_apply, matrixCoordOperator_apply, coordwiseOperator_apply, map_sum,
    map_smul]

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- The tensor product `X ↦ dσ(X) ⊗ 1 + 1 ⊗ ξ(X)` of a matrix Lie action and a Lie action on
`M`, acting on `ι`-tuples of vectors of `M`. -/
def matrixTensorLie (dσ : L →ₗ⁅ℂ⁆ Matrix ι ι ℂ) (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ M) :
    L →ₗ⁅ℂ⁆ Module.End ℂ (ι → M) where
  toFun X := matrixCoordOperator (dσ X) + coordwiseOperator (ξ X)
  map_add' X Y := by
    simp only [map_add]
    abel
  map_smul' c X := by
    simp only [map_smul, RingHom.id_apply, smul_add]
  map_lie' {X Y} := by
    simp only [LieHom.map_lie, Ring.lie_def, map_sub, matrixCoordOperator_mul,
      coordwiseOperator_mul]
    rw [add_mul, mul_add, mul_add, add_mul, mul_add, mul_add,
      matrixCoordOperator_mul_coordwiseOperator (dσ X) (ξ Y),
      matrixCoordOperator_mul_coordwiseOperator (dσ Y) (ξ X)]
    abel

theorem matrixTensorLie_apply (dσ : L →ₗ⁅ℂ⁆ Matrix ι ι ℂ) (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ M) (X : L)
    (f : ι → M) (i : ι) :
    matrixTensorLie dσ ξ X f i = ∑ j, dσ X i j • f j + ξ X (f i) :=
  rfl

end Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

local notation "H" => PiLp 2 (fun _ : ι => E)

omit [Fintype ι] in
private theorem piInclude_apply (a : ι) (v : E) (i : ι) :
    (piInclude (Fib := fun _ : ι => E) a v) i = (Pi.single a v : ι → E) i :=
  rfl

private theorem eq_sum_piInclude (x : H) : x = ∑ j, piInclude (Fib := fun _ : ι => E) j (x j) := by
  ext i
  simp only [WithLp.ofLp_sum, Finset.sum_apply, piInclude_apply]
  simp [Pi.single_apply]

variable {G : Type*} [Group G] (σ : G →* Matrix ι ι ℂ) (π : G →* (E →L[ℂ] E)) (K : Subgroup G)

local notation "αT" => (matrixTensorAction σ π).comp K.subtype
local notation "αB" => π.comp K.subtype
local notation "VT" => (continuousFinite ((matrixTensorAction σ π).comp K.subtype)).toSubmodule
local notation "VB" => (continuousFinite (π.comp K.subtype)).toSubmodule

/-- Every coordinate of a `K`-finite vector of the tensor product is `K`-finite. -/
theorem mem_continuousFinite_matrixTensorAction_coord {v : H} (hv : v ∈ VT) (j : ι) : v j ∈ VB := by
  let O := FiniteVectors.orbitSpan (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp αT) v
  have hO : Module.Finite ℂ O := hv
  let S : Submodule ℂ E := ⨆ l : ι, O.map (PiLp.proj 2 (fun _ : ι => E) l).toLinearMap
  change Module.Finite ℂ (FiniteVectors.orbitSpan _ (v j))
  refine Submodule.finiteDimensional_of_le (S₂ := S) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  change π (k : G) (v j) ∈ S
  have key : ∑ l, σ ((k : G)⁻¹) j l • (matrixTensorAction σ π (k : G) v) l = π (k : G) (v j) := by
    calc ∑ l, σ ((k : G)⁻¹) j l • (matrixTensorAction σ π (k : G) v) l
        = ∑ m, (∑ l, σ ((k : G)⁻¹) j l * σ (k : G) l m) • π (k : G) (v m) := by
          simp only [matrixTensorAction_apply, Finset.smul_sum, smul_smul, Finset.sum_smul]
          exact Finset.sum_comm
      _ = π (k : G) (v j) := by
          simp only [← Matrix.mul_apply, ← map_mul, inv_mul_cancel, map_one, Matrix.one_apply,
            ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← key]
  refine S.sum_mem fun l _ => S.smul_mem _ ?_
  refine Submodule.mem_iSup_of_mem l ?_
  exact Submodule.mem_map_of_mem (f := (PiLp.proj 2 (fun _ : ι => E) l).toLinearMap)
    (FiniteVectors.action_mem_orbitSpan _ k _)

/-- A vector of the tensor product whose coordinates are all `K`-finite is `K`-finite. -/
theorem mem_continuousFinite_matrixTensorAction_of_coord {v : H} (hv : ∀ j, v j ∈ VB) : v ∈ VT := by
  let O (j : ι) :=
    FiniteVectors.orbitSpan (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp αB) (v j)
  have hO (j : ι) : Module.Finite ℂ (O j) := hv j
  let S : Submodule ℂ H :=
    ⨆ i : ι, ⨆ j : ι, (O j).map (piInclude (Fib := fun _ : ι => E) i).toLinearMap
  change Module.Finite ℂ (FiniteVectors.orbitSpan _ v)
  refine Submodule.finiteDimensional_of_le (S₂ := S) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k, rfl⟩
  change matrixTensorAction σ π (k : G) v ∈ S
  rw [eq_sum_piInclude (matrixTensorAction σ π (k : G) v)]
  refine S.sum_mem fun i _ => ?_
  rw [matrixTensorAction_apply, map_sum]
  refine S.sum_mem fun j _ => ?_
  rw [map_smul]
  refine S.smul_mem _ (Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem j ?_))
  exact Submodule.mem_map_of_mem (f := (piInclude (Fib := fun _ : ι => E) i).toLinearMap)
    (FiniteVectors.action_mem_orbitSpan _ k _)

/-- The `K`-finite vectors of the tensor product are the `ι`-tuples of `K`-finite vectors. -/
def matrixTensorFiniteEquiv : VT ≃ₗ[ℂ] (ι → VB) where
  toFun v j := ⟨(v : H) j, mem_continuousFinite_matrixTensorAction_coord σ π K v.2 j⟩
  map_add' v w := funext fun j => Subtype.ext (by simp)
  map_smul' c v := funext fun j => Subtype.ext (by simp)
  invFun f := ⟨WithLp.toLp 2 fun j => (f j : E),
    mem_continuousFinite_matrixTensorAction_of_coord σ π K fun j => (f j).2⟩
  left_inv v := Subtype.ext (by simp)
  right_inv f := funext fun j => Subtype.ext (by simp)

theorem coe_matrixTensorFiniteEquiv_apply (v : VT) (j : ι) :
    (matrixTensorFiniteEquiv σ π K v j : E) = (v : H) j :=
  rfl

theorem coe_matrixTensorFiniteEquiv_symm_apply (f : ι → VB) (j : ι) :
    ((matrixTensorFiniteEquiv σ π K).symm f : H) j = (f j : E) :=
  rfl

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

/-- The tensor product of a matrix Lie action `dσ` and a Lie action `ξ` on the `K`-finite
vectors of `π`, acting on the `K`-finite vectors of `σ ⊗ π`. -/
def matrixTensorFiniteLie (dσ : L →ₗ⁅ℂ⁆ Matrix ι ι ℂ) (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ VB) :
    L →ₗ⁅ℂ⁆ Module.End ℂ VT :=
  (matrixTensorFiniteEquiv σ π K).symm.lieConj.toLieHom.comp (matrixTensorLie dσ ξ)

theorem coe_matrixTensorFiniteLie_apply (dσ : L →ₗ⁅ℂ⁆ Matrix ι ι ℂ)
    (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ VB) (X : L) (v : VT) (i : ι) :
    (matrixTensorFiniteLie σ π K dσ ξ X v : H) i =
      ∑ j, dσ X i j • (v : H) j + (ξ X (matrixTensorFiniteEquiv σ π K v i) : E) := by
  simp only [matrixTensorFiniteLie, LieHom.coe_comp, Function.comp_apply,
    LieEquiv.coe_toLieHom, LinearEquiv.lieConj_apply, LinearEquiv.conj_apply,
    LinearEquiv.symm_symm, LinearMap.coe_comp, LinearEquiv.coe_coe,
    coe_matrixTensorFiniteEquiv_symm_apply, matrixTensorLie_apply, Submodule.coe_add,
    Submodule.coe_sum, Submodule.coe_smul, coe_matrixTensorFiniteEquiv_apply]

/-- The derivative of the tensor product along a curve through the identity, from the
derivatives of the matrix entries and of the coordinates. -/
theorem hasDerivAt_matrixTensorAction {c : ℝ → G} (hc : c 0 = 1) {A : Matrix ι ι ℂ}
    (hA : ∀ i j, HasDerivAt (fun t => σ (c t) i j) (A i j) 0) {x : H} {w : ι → E}
    (hw : ∀ j, HasDerivAt (fun t => π (c t) (x j)) (w j) 0) :
    HasDerivAt (fun t => matrixTensorAction σ π (c t) x)
      (WithLp.toLp 2 fun i => ∑ j, A i j • x j + w i) 0 := by
  have hcoord : HasDerivAt (fun t => fun i => ∑ j, σ (c t) i j • π (c t) (x j))
      (fun i => ∑ j, A i j • x j + w i) 0 := by
    rw [hasDerivAt_pi]
    intro i
    have h := HasDerivAt.sum (u := Finset.univ) fun j _ => (hA i j).smul (hw j)
    convert h using 1
    · funext t
      simp only [Finset.sum_apply, Pi.smul_apply']
    · simp [hc, Matrix.one_apply, Finset.sum_add_distrib, add_comm]
  have h := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => E)).symm.hasFDerivAt.comp_hasDerivAt
    (0 : ℝ) hcoord
  convert h using 1
  · funext t
    ext i
    simp [matrixTensorAction_apply]
  · rfl

/-- The tensor Lie action differentiates the tensor product along a curve through the
identity, when `dσ` differentiates `σ` and `ξ` differentiates `π` along the curve. -/
theorem hasDerivAt_matrixTensorFiniteLie (dσ : L →ₗ⁅ℂ⁆ Matrix ι ι ℂ)
    (ξ : L →ₗ⁅ℂ⁆ Module.End ℂ VB) {c : ℝ → G} (hc : c 0 = 1) (X : L)
    (hσ : ∀ i j, HasDerivAt (fun t => σ (c t) i j) (dσ X i j) 0)
    (hπ : ∀ v : VB, HasDerivAt (fun t => π (c t) (v : E)) (ξ X v : E) 0) (v : VT) :
    HasDerivAt (fun t => matrixTensorAction σ π (c t) (v : H))
      (matrixTensorFiniteLie σ π K dσ ξ X v : H) 0 := by
  have h := hasDerivAt_matrixTensorAction σ π hc hσ (x := (v : H))
    (fun j => hπ (matrixTensorFiniteEquiv σ π K v j))
  convert h using 1
  ext i
  rw [coe_matrixTensorFiniteLie_apply]

end Langlands.Archimedean
