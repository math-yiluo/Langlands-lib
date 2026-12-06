import Langlands.Representation.NormalizedIntertwining.RegularEvalAnalytic

/-! # The parameter slice and difference of an adjacent exchange -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open Plancherel Plancherel.UnramifiedOperatorFamily

universe uF

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (T : F.TopologicalData) {ι κ : Type}

section Pullback

variable {T}
variable
  (a : letI := T.topology; (ι → F.Carrierˣ) →ₜ* (κ → F.Carrierˣ))
  (ha : ∀ x ∈ commonNormKernel (parameterNorms T ι),
    a x ∈ commonNormKernel (parameterNorms T κ))

/-- Pull back a parameter character along a continuous coordinate homomorphism
that carries the common norm kernel into the common norm kernel. -/
def pullbackParameterCharacter (χ : ParameterCharacter T κ) : ParameterCharacter T ι :=
  letI := T.topology
  ⟨χ.val.comp a, fun x hx => χ.property (ha x hx)⟩

/-- Pullback of regular functions by the induced map of character points.
Each evaluation at `x` pulls back to evaluation at `a x`. -/
def pullbackRegularParameter : RegularFunction T ι →ₐ[ℂ] RegularFunction T κ := by
  let := T.topology
  let A := unramifiedRegularFunctions (parameterNorms T ι)
  let C := unramifiedRegularFunctions (parameterNorms T κ)
  let φ : (ParameterCharacter T ι → ℂ) →ₐ[ℂ] (ParameterCharacter T κ → ℂ) :=
    { toFun := fun f χ => f (pullbackParameterCharacter a ha χ)
      map_one' := rfl
      map_mul' _ _ := rfl
      map_zero' := rfl
      map_add' _ _ := rfl
      commutes' _ := rfl }
  refine (φ.comp A.val).codRestrict C fun b => ?_
  change b.val ∈ C.comap φ
  refine Algebra.adjoin_le (S := C.comap φ) ?_ b.property
  rintro _ ⟨x, rfl⟩
  change unramifiedEvaluation (parameterNorms T κ) (a x) ∈ C
  exact (unramifiedEvaluationRegular (parameterNorms T κ) (a x)).property

@[simp]
theorem pullbackRegularParameter_apply (b : RegularFunction T ι) (χ : ParameterCharacter T κ) :
    (pullbackRegularParameter a ha b).val χ = b.val (pullbackParameterCharacter a ha χ) :=
  rfl

/-- Vectorwise polynomial operators pull back along the same map of parameter characters. -/
theorem isPolynomialOperatorOn_pullbackParameter
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {A : ParameterCharacter T ι → V →ₗ[ℂ] W}
    (hA : letI := T.topology
      IsPolynomialOperatorOn (Set.univ : Set (ParameterCharacter T ι)) (fun χ => A χ.val)) :
    letI := T.topology
    IsPolynomialOperatorOn (Set.univ : Set (ParameterCharacter T κ))
      (fun χ => A (pullbackParameterCharacter a ha χ.val)) := by
  let := T.topology
  intro v
  obtain ⟨n, b, w, hw⟩ := hA v
  exact ⟨n, fun l => pullbackRegularParameter a ha (b l), w,
    fun χ => hw ⟨pullbackParameterCharacter a ha χ.val, Set.mem_univ _⟩⟩

end Pullback

variable [DecidableEq ι]

/-- The one-variable slice placing the given parameter at block `i`. -/
def adjacentSlice (i : ι) (z : Unit → ℂ) : ι → ℂ :=
  fun k => if k = i then z () else 0

/-- The active one-variable parameter of the exchange of blocks `i` and `j`. -/
def adjacentDifference (i j : ι) (s : ι → ℂ) : Unit → ℂ :=
  fun _ => s i - s j

@[simp]
theorem adjacentDifference_slice {i j : ι} (hij : i ≠ j) (z : Unit → ℂ) :
    adjacentDifference i j (adjacentSlice i z) = z := by
  funext u
  cases u
  simp [adjacentDifference, adjacentSlice, hij.symm]

/-- The coordinate homomorphism inducing the inclusion of the one-variable slice. -/
def adjacentSliceCoordinates (i : ι) :
    letI := T.topology
    (ι → F.Carrierˣ) →ₜ* (Unit → F.Carrierˣ) :=
  letI := T.topology
  { toFun := fun x _ => x i
    map_one' := rfl
    map_mul' _ _ := rfl
    continuous_toFun := continuous_pi fun _ => continuous_apply i }

/-- The coordinate homomorphism inducing the ratio of the two active characters. -/
def adjacentDifferenceCoordinates (i j : ι) :
    letI := T.topology
    (Unit → F.Carrierˣ) →ₜ* (ι → F.Carrierˣ) := by
  let := T.topology
  let := isTopologicalRing T
  refine
    { toFun := fun y k => if k = i then y () else if k = j then (y ())⁻¹ else 1
      map_one' := ?_
      map_mul' := ?_
      continuous_toFun := ?_ }
  · funext k
    split_ifs <;> simp
  · intro y z
    funext k
    simp only [Pi.mul_apply]
    split_ifs <;> simp [mul_comm]
  · apply continuous_pi
    intro k
    by_cases hi : k = i
    · simp only [ite_eq_left hi]
      exact continuous_apply ()
    by_cases hj : k = j
    · simp only [ite_eq_right hi, ite_eq_left hj]
      exact (continuous_apply (A := fun _ : Unit => F.Carrierˣ) ()).inv
    · simp only [ite_eq_right hi, ite_eq_right hj]
      exact continuous_const

private theorem adjacentDifferenceCoordinates_apply (i j : ι) (y : Unit → F.Carrierˣ) (k : ι) :
    adjacentDifferenceCoordinates T i j y k =
      if k = i then y () else if k = j then (y ())⁻¹ else 1 :=
  rfl

omit [DecidableEq ι] in
theorem adjacentSliceCoordinates_kernel (i : ι) :
    ∀ x ∈ commonNormKernel (parameterNorms T ι),
      adjacentSliceCoordinates T i x ∈ commonNormKernel (parameterNorms T Unit) := by
  intro x hx
  rw [mem_commonNormKernel] at hx ⊢
  intro k
  exact hx i

theorem adjacentDifferenceCoordinates_kernel (i j : ι) :
    ∀ y ∈ commonNormKernel (parameterNorms T Unit),
      adjacentDifferenceCoordinates T i j y ∈ commonNormKernel (parameterNorms T ι) := by
  intro y hy
  rw [mem_commonNormKernel] at hy ⊢
  intro k
  have h : T.normalizedAbsUnits (y ()) = 1 := hy ()
  change T.normalizedAbsUnits (if k = i then y () else if k = j then (y ())⁻¹ else 1) = 1
  split_ifs <;> simp [h]

@[simp]
theorem pullbackParameterCharacter_adjacentSlice [Fintype ι] (i : ι) (z : Unit → ℂ) :
    pullbackParameterCharacter (adjacentSliceCoordinates T i)
      (adjacentSliceCoordinates_kernel T i) (parameterPoint T z) =
        parameterPoint T (adjacentSlice i z) := by
  let := T.topology
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro x
  apply Units.ext
  change ((parameterCharacter T z (adjacentSliceCoordinates T i x) : ℂˣ) : ℂ) =
    ((parameterCharacter T (adjacentSlice i z) x : ℂˣ) : ℂ)
  rw [parameterCharacter_apply_eq, parameterCharacter_apply_eq]
  unfold parameterExponential
  congr 1
  rw [Fintype.sum_unique, Finset.sum_eq_single i]
  · simp only [adjacentSlice, ite_true]
    rfl
  · intro k _ hki
    simp [adjacentSlice, hki]
  · simp

@[simp]
theorem pullbackParameterCharacter_adjacentDifference [Fintype ι]
    {i j : ι} (hij : i ≠ j) (s : ι → ℂ) :
    pullbackParameterCharacter (adjacentDifferenceCoordinates T i j)
      (adjacentDifferenceCoordinates_kernel T i j) (parameterPoint T s) =
        parameterPoint T (adjacentDifference i j s) := by
  let := T.topology
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro y
  apply Units.ext
  change ((parameterCharacter T s (adjacentDifferenceCoordinates T i j y) : ℂˣ) : ℂ) =
    ((parameterCharacter T (adjacentDifference i j s) y : ℂˣ) : ℂ)
  rw [parameterCharacter_apply_eq, parameterCharacter_apply_eq]
  unfold parameterExponential
  congr 1
  rw [Fintype.sum_unique (ι := Unit)]
  let f (k : ι) : ℂ := -s k * ((Real.log T.residueCardinality : ℂ) *
    (T.ord (adjacentDifferenceCoordinates T i j y k : F.Carrier) : ℂ))
  change ∑ k, f k = _
  have hf : ∑ k, f k = f i + f j := by
    rw [← Finset.sum_pair hij]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) ?_
    intro k _ hk
    have hki : k ≠ i := fun e => hk (by simp [e])
    have hkj : k ≠ j := fun e => hk (by simp [e])
    simp [f, adjacentDifferenceCoordinates_apply, hki, hkj, T.ord_one]
  rw [hf]
  simp only [f, adjacentDifference, adjacentDifferenceCoordinates_apply, ite_true, hij.symm,
    ite_false, Units.val_inv_eq_inv_val,
    T.ord_inv, Int.cast_neg]
  ring

end Langlands.NormalizedIntertwining
