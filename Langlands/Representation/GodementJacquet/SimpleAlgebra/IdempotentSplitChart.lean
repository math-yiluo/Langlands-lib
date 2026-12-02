import Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInduction
import Langlands.Algebra.CentralSimpleScalarExtension
import Mathlib.LinearAlgebra.Projection

/-! # Splitting charts adapted to an idempotent -/

noncomputable section

namespace Langlands.GodementJacquet.SimpleAlgebra

open Langlands.Brauer Langlands.CentralSimple
open Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
open scoped TensorProduct

section AdaptedBasis

variable {L B : Type*} [Field L] [Ring B] [Algebra L B] {e : B}

private theorem exists_adaptedChart {n : ℕ} (φ : B ≃ₐ[L] Matrix (Fin n) (Fin n) L)
    (he : IsIdempotentElem e) :
    ∃ r t : ℕ, ∃ E : B ≃ₐ[L] Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) L,
      E e = Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) L) 0 0 0 := by
  classical
  let W := Fin n → L
  let E₀ : B ≃ₐ[L] Module.End L W := φ.trans (Matrix.toLinAlgEquiv (Pi.basisFun L (Fin n)))
  let T := E₀ e
  have hT : IsIdempotentElem T := he.map E₀
  let join := Submodule.prodEquivOfIsCompl T.range T.ker
    (LinearMap.IsIdempotentElem.isCompl hT)
  let br := Module.finBasis L T.range
  let bt := Module.finBasis L T.ker
  let b := (br.prod bt).map join
  refine ⟨_, _, E₀.trans (LinearMap.toMatrixAlgEquiv b), ?_⟩
  have hinl (j : Fin (Module.finrank L T.range)) : T (b (Sum.inl j)) = b (Sum.inl j) := by
    apply (LinearMap.IsIdempotentElem.mem_range_iff hT).mp
    have hb : b (Sum.inl j) = (br j : W) := by
      simp [b, join, Module.Basis.map_apply, Module.Basis.prod_apply]
    rw [hb]
    exact (br j).property
  have hinr (j : Fin (Module.finrank L T.ker)) : T (b (Sum.inr j)) = 0 := by
    apply LinearMap.mem_ker.mp
    have hb : b (Sum.inr j) = (bt j : W) := by
      simp [b, join, Module.Basis.map_apply, Module.Basis.prod_apply]
    rw [hb]
    exact (bt j).property
  refine Matrix.ext fun i j => ?_
  change LinearMap.toMatrixAlgEquiv b T i j = _
  rw [LinearMap.toMatrixAlgEquiv_apply]
  cases j with
  | inl j =>
    rw [hinl, Module.Basis.repr_self]
    cases i with
    | inl i =>
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.one_apply, Finsupp.single_apply, Sum.inl.injEq]
      by_cases h : i = j
      · subst j
        simp only [ite_true]
      · simp only [h, Ne.symm h, ite_false]
    | inr i => simp only [Finsupp.single_apply, Sum.inl_ne_inr, ite_false,
        Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
  | inr j =>
    rw [hinr]
    cases i <;> simp only [map_zero, Finsupp.zero_apply, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply]

end AdaptedBasis

section Projections

variable {F L : Type*} [Field F] [Field L] [Algebra F L]
variable {V C M D : Type*} [AddCommGroup V] [Module F V] [AddCommGroup C] [Module F C]
variable [AddCommGroup M] [Module L M] [AddCommGroup D] [Module L D]

private def ofSplitProjections (p : V →ₗ[F] C) (i : C →ₗ[F] V)
    (hp : p.comp i = LinearMap.id) (φ : L ⊗[F] V ≃ₗ[L] M)
    (project : M →ₗ[L] D) (include_ : D →ₗ[L] M) (hproject : ∀ x, project (include_ x) = x)
    (hφ : ∀ v, φ ((i.comp p).baseChange L v) = include_ (project (φ v))) :
    L ⊗[F] C ≃ₗ[L] D := by
  have hs : ∀ x, p.baseChange L (i.baseChange L x) = x := by
    intro x
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hp, LinearMap.baseChange_id]
    rfl
  have hcomm : ∀ v, φ (i.baseChange L (p.baseChange L v)) = include_ (project (φ v)) := by
    intro v
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hφ]
  refine
    { project.comp (φ.toLinearMap.comp (i.baseChange L)) with
      invFun := fun x => p.baseChange L (φ.symm (include_ x))
      left_inv := ?_
      right_inv := ?_ }
  · intro x
    change p.baseChange L (φ.symm (include_ (project (φ (i.baseChange L x))))) = x
    rw [← hcomm, φ.symm_apply_apply, hs, hs]
  · intro x
    change project (φ (i.baseChange L (p.baseChange L (φ.symm (include_ x))))) = x
    rw [hcomm, φ.apply_symm_apply, hproject, hproject]

private theorem ofSplitProjections_compat (p : V →ₗ[F] C) (i : C →ₗ[F] V)
    (hp : p.comp i = LinearMap.id) (φ : L ⊗[F] V ≃ₗ[L] M)
    (project : M →ₗ[L] D) (include_ : D →ₗ[L] M) (hproject : ∀ x, project (include_ x) = x)
    (hφ : ∀ v, φ ((i.comp p).baseChange L v) = include_ (project (φ v)))
    (x : L ⊗[F] C) :
    φ (i.baseChange L x) = include_ (ofSplitProjections p i hp φ project include_ hproject hφ x) := by
  change φ (i.baseChange L x) = include_ (project (φ (i.baseChange L x)))
  rw [← hφ, LinearMap.baseChange_comp, LinearMap.comp_apply]
  have hs : p.baseChange L (i.baseChange L x) = x := by
    rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp, hp, LinearMap.baseChange_id]
    rfl
  rw [hs]

end Projections

section CornerProjections

variable {F L B : Type*} [Field F] [Field L] [Algebra F L] [Ring B] [Algebra F B] {e : B}

private def projectCorner (he : IsIdempotentElem e) : B →ₗ[F] he.Corner where
  toFun := toCorner he
  map_add' x y := Subtype.ext (by simp only [toCorner_val, mul_add, add_mul]; rfl)
  map_smul' t x := Subtype.ext (by simp only [toCorner_val, mul_smul_comm, smul_mul_assoc]; rfl)

private theorem projectCorner_comp (he : IsIdempotentElem e) :
    (projectCorner he).comp (cornerInclusion F he) = LinearMap.id := by
  ext a
  apply Subtype.ext
  change e * a.val * e = a.val
  obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).mp a.property
  rw [hl, hr]

private theorem baseChange_mulLeftRight (a b : B) (x : L ⊗[F] B) :
    ((LinearMap.mulRight F b).comp (LinearMap.mulLeft F a)).baseChange L x =
      (1 ⊗ₜ[F] a) * x * (1 ⊗ₜ[F] b) := by
  induction x using TensorProduct.inductionOn with
  | tmul t y => simp [LinearMap.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul]
  | add x y hx hy => simp only [map_add, hx, hy, mul_add, add_mul]

private theorem baseChange_cornerInclusion_mul (he : IsIdempotentElem e)
    (x y : L ⊗[F] he.Corner) :
    (cornerInclusion F he).baseChange L (x * y) =
      (cornerInclusion F he).baseChange L x * (cornerInclusion F he).baseChange L y := by
  let i := (cornerInclusion F he).baseChange L
  change i (x * y) = i x * i y
  induction x using TensorProduct.inductionOn with
  | add x z hx hz => simp only [add_mul, map_add, hx, hz]
  | tmul t a =>
    induction y using TensorProduct.inductionOn with
    | add y z hy hz => simp only [mul_add, map_add, hy, hz]
    | tmul u b =>
      simp only [i, Algebra.TensorProduct.tmul_mul_tmul, LinearMap.baseChange_tmul]
      rfl

private def projectUpper (e : B) : B →ₗ[F] offDiagonalCorner F e :=
  (cornerProjection F e).rangeRestrict

private theorem projectUpper_comp (he : IsIdempotentElem e) :
    (projectUpper e).comp (offDiagonalCorner F e).subtype = LinearMap.id := by
  ext z
  obtain ⟨x, hx⟩ := z.property
  change e * z.val * (1 - e) = z.val
  rw [← hx, cornerProjection_apply]
  simp only [← mul_assoc, he.eq]
  rw [mul_assoc (e * x), he.one_sub.eq]

end CornerProjections

section MatrixProjections

variable {L : Type*} [Field L] {r t : ℕ}

local notation "Block" => Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) L
local notation "First" => Matrix (Fin r) (Fin r) L
local notation "Second" => Matrix (Fin t) (Fin t) L
local notation "UpperBlock" => Matrix (Fin r) (Fin t) L

private def extractFirst : Block →ₗ[L] First where
  toFun := Matrix.toBlocks₁₁
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def extractSecond : Block →ₗ[L] Second where
  toFun := Matrix.toBlocks₂₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def extractUpper : Block →ₗ[L] UpperBlock where
  toFun := Matrix.toBlocks₁₂
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def insertFirst : First →ₗ[L] Block where
  toFun a := Matrix.fromBlocks a 0 0 0
  map_add' _ _ := Matrix.ext (fun i j => by cases i <;> cases j <;> simp)
  map_smul' _ _ := Matrix.ext (fun i j => by cases i <;> cases j <;> simp)

private def insertSecond : Second →ₗ[L] Block where
  toFun d := Matrix.fromBlocks 0 0 0 d
  map_add' _ _ := Matrix.ext (fun i j => by cases i <;> cases j <;> simp)
  map_smul' _ _ := Matrix.ext (fun i j => by cases i <;> cases j <;> simp)

private def insertUpper : UpperBlock →ₗ[L] Block where
  toFun z := Matrix.fromBlocks 0 z 0 0
  map_add' _ _ := Matrix.ext (fun i j => by cases i <;> cases j <;> simp)
  map_smul' _ _ := Matrix.ext (fun i j => by cases i <;> cases j <;> simp)

private theorem sandwichFirst (x : Block) :
    Matrix.fromBlocks (1 : First) 0 0 0 * x * Matrix.fromBlocks (1 : First) 0 0 0 =
      Matrix.fromBlocks x.toBlocks₁₁ 0 0 0 := by
  rw [← Matrix.fromBlocks_toBlocks x]
  simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₁,
    Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero]

private theorem sandwichSecond (x : Block) :
    Matrix.fromBlocks 0 0 0 (1 : Second) * x * Matrix.fromBlocks 0 0 0 (1 : Second) =
      Matrix.fromBlocks 0 0 0 x.toBlocks₂₂ := by
  rw [← Matrix.fromBlocks_toBlocks x]
  simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₂₂,
    Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

private theorem sandwichUpper (x : Block) :
    Matrix.fromBlocks (1 : First) 0 0 0 * x * Matrix.fromBlocks 0 0 0 (1 : Second) =
      Matrix.fromBlocks 0 x.toBlocks₁₂ 0 0 := by
  rw [← Matrix.fromBlocks_toBlocks x]
  simp only [Matrix.fromBlocks_multiply, Matrix.toBlocks_fromBlocks₁₂,
    Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

private theorem complement_firstBlock :
    (1 : Block) - Matrix.fromBlocks (1 : First) 0 0 0 =
      Matrix.fromBlocks 0 0 0 (1 : Second) := by
  rw [sub_eq_iff_eq_add, Matrix.fromBlocks_add, zero_add, add_zero, add_zero, add_zero,
    Matrix.fromBlocks_one]

end MatrixProjections

section Splitting

variable (F L : Type*) [Field F] [Field L] [Algebra F L]
variable {B : Type*} [Ring B] [Algebra F B] {e : B}

/-- A matrix chart over a field extension that carries the two diagonal corners and the
upper corner to the corresponding matrix blocks. -/
structure IdempotentSplitChart (he : IsIdempotentElem e) (r t : ℕ) where
  ambient : L ⊗[F] B ≃ₐ[L] Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) L
  first : L ⊗[F] he.Corner ≃ₐ[L] Matrix (Fin r) (Fin r) L
  second : L ⊗[F] he.one_sub.Corner ≃ₐ[L] Matrix (Fin t) (Fin t) L
  upper : L ⊗[F] offDiagonalCorner F e ≃ₗ[L] Matrix (Fin r) (Fin t) L
  ambient_idempotent : ambient (1 ⊗ₜ[F] e) = Matrix.fromBlocks 1 0 0 0
  first_eq : ∀ a, ambient ((cornerInclusion F he).baseChange L a) =
    Matrix.fromBlocks (first a) 0 0 0
  second_eq : ∀ d, ambient ((cornerInclusion F he.one_sub).baseChange L d) =
    Matrix.fromBlocks 0 0 0 (second d)
  upper_eq : ∀ z, ambient ((offDiagonalCorner F e).subtype.baseChange L z) =
    Matrix.fromBlocks 0 (upper z) 0 0

/-- The ambient reduced degree is the sum of the two matrix block sizes. -/
theorem IdempotentSplitChart.reducedDegree_eq {he : IsIdempotentElem e} {r t : ℕ}
    (C : IdempotentSplitChart F L he r t) : reducedDegree F B = r + t := by
  have hrank : Module.finrank F B = (r + t) * (r + t) := calc
    Module.finrank F B = Module.finrank L (L ⊗[F] B) := Module.finrank_baseChange.symm
    _ = Module.finrank L (Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) L) :=
      C.ambient.toLinearEquiv.finrank_eq
    _ = (r + t) * (r + t) := by simp [Module.finrank_matrix]
  rw [reducedDegree, hrank, Nat.sqrt_eq]

private def mkIdempotentSplitChart (he : IsIdempotentElem e) {r t : ℕ}
    (E : L ⊗[F] B ≃ₐ[L] Matrix (Fin r ⊕ Fin t) (Fin r ⊕ Fin t) L)
    (hE : E (1 ⊗ₜ[F] e) = Matrix.fromBlocks 1 0 0 0) :
    IdempotentSplitChart F L he r t := by
  have hEc : E (1 ⊗ₜ[F] (1 - e)) = Matrix.fromBlocks 0 0 0 1 := by
    rw [TensorProduct.tmul_sub, ← Algebra.TensorProduct.one_def, map_sub, map_one, hE,
      complement_firstBlock]
  let C₁ := cornerInclusion F he
  let C₂ := cornerInclusion F he.one_sub
  let U := (offDiagonalCorner F e).subtype
  have h₁ (x : L ⊗[F] B) : E ((C₁.comp (projectCorner he)).baseChange L x) =
      insertFirst (extractFirst (E x)) := by
    change E (((LinearMap.mulRight F e).comp (LinearMap.mulLeft F e)).baseChange L x) = _
    rw [baseChange_mulLeftRight, map_mul, map_mul, hE]
    exact sandwichFirst (E x)
  have h₂ (x : L ⊗[F] B) : E ((C₂.comp (projectCorner he.one_sub)).baseChange L x) =
      insertSecond (extractSecond (E x)) := by
    change E (((LinearMap.mulRight F (1 - e)).comp (LinearMap.mulLeft F (1 - e))).baseChange L x) = _
    rw [baseChange_mulLeftRight, map_mul, map_mul, hEc]
    exact sandwichSecond (E x)
  have hU (x : L ⊗[F] B) : E ((U.comp (projectUpper e)).baseChange L x) =
      insertUpper (extractUpper (E x)) := by
    change E (((LinearMap.mulRight F (1 - e)).comp (LinearMap.mulLeft F e)).baseChange L x) = _
    rw [baseChange_mulLeftRight, map_mul, map_mul, hE, hEc]
    exact sandwichUpper (E x)
  let L₁ := ofSplitProjections (projectCorner he) C₁ (projectCorner_comp he)
    E.toLinearEquiv extractFirst insertFirst (fun _ => rfl) h₁
  let L₂ := ofSplitProjections (projectCorner he.one_sub) C₂ (projectCorner_comp he.one_sub)
    E.toLinearEquiv extractSecond insertSecond (fun _ => rfl) h₂
  let LU := ofSplitProjections (projectUpper e) U (projectUpper_comp he)
    E.toLinearEquiv extractUpper insertUpper (fun _ => rfl) hU
  have hL₁ (x : L ⊗[F] he.Corner) : E (C₁.baseChange L x) = Matrix.fromBlocks (L₁ x) 0 0 0 :=
    ofSplitProjections_compat (projectCorner he) C₁ (projectCorner_comp he)
      E.toLinearEquiv extractFirst insertFirst (fun _ => rfl) h₁ x
  have hL₂ (x : L ⊗[F] he.one_sub.Corner) : E (C₂.baseChange L x) =
      Matrix.fromBlocks 0 0 0 (L₂ x) :=
    ofSplitProjections_compat (projectCorner he.one_sub) C₂ (projectCorner_comp he.one_sub)
      E.toLinearEquiv extractSecond insertSecond (fun _ => rfl) h₂ x
  have hOne₁ : L₁ 1 = 1 := by
    have h := hL₁ 1
    have hOne : C₁.baseChange L 1 = 1 ⊗ₜ[F] e := by
      rw [Algebra.TensorProduct.one_def, LinearMap.baseChange_tmul]
      rfl
    rw [hOne, hE] at h
    simpa only [Matrix.toBlocks_fromBlocks₁₁] using congrArg Matrix.toBlocks₁₁ h.symm
  have hMul₁ (x y : L ⊗[F] he.Corner) : L₁ (x * y) = L₁ x * L₁ y := by
    have h := hL₁ (x * y)
    rw [show C₁.baseChange L (x * y) = C₁.baseChange L x * C₁.baseChange L y from
      baseChange_cornerInclusion_mul he x y, map_mul, hL₁ x, hL₁ y, Matrix.fromBlocks_multiply] at h
    simpa only [Matrix.toBlocks_fromBlocks₁₁, Matrix.mul_zero, add_zero] using
      congrArg Matrix.toBlocks₁₁ h.symm
  have hOne₂ : L₂ 1 = 1 := by
    have h := hL₂ 1
    have hOne : C₂.baseChange L 1 = 1 ⊗ₜ[F] (1 - e) := by
      rw [Algebra.TensorProduct.one_def, LinearMap.baseChange_tmul]
      rfl
    rw [hOne, hEc] at h
    simpa only [Matrix.toBlocks_fromBlocks₂₂] using congrArg Matrix.toBlocks₂₂ h.symm
  have hMul₂ (x y : L ⊗[F] he.one_sub.Corner) : L₂ (x * y) = L₂ x * L₂ y := by
    have h := hL₂ (x * y)
    rw [show C₂.baseChange L (x * y) = C₂.baseChange L x * C₂.baseChange L y from
      baseChange_cornerInclusion_mul he.one_sub x y, map_mul, hL₂ x, hL₂ y,
      Matrix.fromBlocks_multiply] at h
    simpa only [Matrix.toBlocks_fromBlocks₂₂, Matrix.mul_zero, zero_add] using
      congrArg Matrix.toBlocks₂₂ h.symm
  let A₁ : (L ⊗[F] he.Corner) ≃ₐ[L] Matrix (Fin r) (Fin r) L :=
    AlgEquiv.ofLinearEquiv L₁ hOne₁ hMul₁
  let A₂ : (L ⊗[F] he.one_sub.Corner) ≃ₐ[L] Matrix (Fin t) (Fin t) L :=
    AlgEquiv.ofLinearEquiv L₂ hOne₂ hMul₂
  exact ⟨E, A₁, A₂, LU, hE, hL₁, hL₂, fun z =>
    ofSplitProjections_compat (projectUpper e) U (projectUpper_comp he)
      E.toLinearEquiv extractUpper insertUpper (fun _ => rfl) hU z⟩

variable [FiniteDimensional F B] [Algebra.IsCentral F B] [IsSimpleRing B] [IsAlgClosed L]

/-- Choose one common splitting chart for the algebra and the three corner spaces. -/
def idempotentSplitChart (he : IsIdempotentElem e) : IdempotentSplitChart F L he
    (reducedDegree F he.Corner) (reducedDegree F he.one_sub.Corner) := by
  classical
  apply Classical.choice
  let j : B →ₐ[F] L ⊗[F] B := Algebra.TensorProduct.includeRight
  obtain ⟨φ⟩ := exists_matrix_chart_reducedDegree F B L
  obtain ⟨r, t, E, hE⟩ := exists_adaptedChart φ (he.map j)
  let C := mkIdempotentSplitChart F L he E hE
  rw [← matrix_size_eq_reducedDegree F he.Corner L r C.first,
    ← matrix_size_eq_reducedDegree F he.one_sub.Corner L t C.second]
  exact ⟨C⟩

end Splitting

end Langlands.GodementJacquet.SimpleAlgebra
