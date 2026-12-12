import Langlands.Covering.GenuineBlockAverageCalculus

/-! # Invariance of iterated block averages for rationally invariant functions -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Covering.GenuineAutomorphic

open MeasureTheory Langlands.GeneralLinear Langlands.Global NumberField Multiplicative

universe u v
variable {K : Type u} [Field K] [NumberField K] {a b r : ℕ}

section Quotient

local notation "Rect" => Matrix (Fin a) (Fin b) (Adeles K)
local notation "Q" => Matrix (Fin a) (Fin b) (AdeleQuotient K)

private theorem reduce_add (X Y : Rect) :
    matrixQuotientMap (X + Y) = matrixQuotientMap X + matrixQuotientMap Y := by
  ext i j
  exact map_add (adeleQuotientMap K) (X i j) (Y i j)

private def rationalAction (M : Matrix (Fin a) (Fin a) K) (N : Matrix (Fin b) (Fin b) K)
    (x : Q) : Q := matrixQuotientMap (M.map (diagonal K) * matrixLift x * N.map (diagonal K))

private theorem rationalAction_mk (M : Matrix (Fin a) (Fin a) K) (N : Matrix (Fin b) (Fin b) K)
    (X : Rect) : rationalAction M N (matrixQuotientMap X) =
      matrixQuotientMap (M.map (diagonal K) * X * N.map (diagonal K)) := by
  obtain ⟨C, hC⟩ := exists_rational_of_matrixQuotientMap_eq
    (matrixQuotientMap_matrixLift (matrixQuotientMap X)).symm
  unfold rationalAction
  rw [hC, Matrix.mul_add, Matrix.add_mul, ← Matrix.map_mul, ← Matrix.map_mul, reduce_add]
  have hz : matrixQuotientMap ((M * C * N).map (diagonal K)) = 0 := by
    ext i j
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨(M * C * N) i j, rfl⟩
  rw [hz, zero_add]

private theorem continuous_rationalAction (M : Matrix (Fin a) (Fin a) K)
    (N : Matrix (Fin b) (Fin b) K) : Continuous (rationalAction M N) := by
  have hq := isOpenQuotientMap_matrixQuotientMap (K := K) a b
  rw [← hq.continuous_comp_iff, show rationalAction M N ∘ matrixQuotientMap = _ from
    funext (rationalAction_mk M N)]
  exact hq.continuous.comp ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const)

private theorem rationalAction_leftInverse (M M' : Matrix (Fin a) (Fin a) K)
    (N N' : Matrix (Fin b) (Fin b) K) (hM : M' * M = 1) (hN : N * N' = 1) :
    Function.LeftInverse (rationalAction M' N') (rationalAction M N) := by
  intro x
  change rationalAction M' N' (matrixQuotientMap (M.map (diagonal K) * matrixLift x * N.map (diagonal K))) = x
  rw [rationalAction_mk, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    Matrix.mul_assoc _ (N.map _) _, ← Matrix.map_mul, ← Matrix.map_mul, hM, hN,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.map_one _ (map_zero _) (map_one _),
    Matrix.one_mul, Matrix.mul_one, matrixQuotientMap_matrixLift]

/-- The additive homeomorphism of the matrix quotient induced by left and right
 multiplication by rational invertible matrices with specified inverses. -/
def matrixQuotientMulEquiv (M M' : Matrix (Fin a) (Fin a) K)
    (N N' : Matrix (Fin b) (Fin b) K) (hM : M' * M = 1) (hM' : M * M' = 1)
    (hN : N * N' = 1) (hN' : N' * N = 1) : Q ≃ₜ+ Q where
  toFun := rationalAction M N
  invFun := rationalAction M' N'
  left_inv := rationalAction_leftInverse M M' N N' hM hN
  right_inv := rationalAction_leftInverse M' M N' N hM' hN'
  continuous_toFun := continuous_rationalAction M N
  continuous_invFun := continuous_rationalAction M' N'
  map_add' x y := by
    obtain ⟨X, rfl⟩ := (isOpenQuotientMap_matrixQuotientMap (K := K) a b).surjective x
    obtain ⟨Y, rfl⟩ := (isOpenQuotientMap_matrixQuotientMap (K := K) a b).surjective y
    rw [← reduce_add, rationalAction_mk, rationalAction_mk, rationalAction_mk,
      Matrix.mul_add, Matrix.add_mul, reduce_add]

private local instance (a b : ℕ) : MeasurableSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := borel _
private local instance (a b : ℕ) : BorelSpace (Matrix (Fin a) (Fin b) (AdeleQuotient K)) := ⟨rfl⟩

variable [CompactSpace (AdeleQuotient K)]

private theorem integral_action (e : Q ≃ₜ+ Q) (f : Q → ℂ) :
    (∫ x, f (e x) ∂matrixQuotientHaar K a b) = ∫ x, f x ∂matrixQuotientHaar K a b := by
  let := matrixQuotientHaar_isAddHaarMeasure K a b
  let : IsProbabilityMeasure (matrixQuotientHaar K a b) := ⟨matrixQuotientHaar_univ K a b⟩
  have he : Measure.map e (matrixQuotientHaar K a b) = matrixQuotientHaar K a b :=
    Measure.isAddHaarMeasure_eq_of_isProbabilityMeasure _ _
  have h := integral_map_equiv (μ := matrixQuotientHaar K a b) e.toHomeomorph.toMeasurableEquiv f
  rw [show Measure.map e.toHomeomorph.toMeasurableEquiv (matrixQuotientHaar K a b) = _ from he] at h
  exact h.symm

private theorem average_lift {E : Type v} [Group E] {u : AdelicBlockUnipotent K a b →* E}
    {f : E → ℂ} (hf : IsRationallyPeriodic u f) (Y : AdelicBlockUnipotent K a b) (g : E) :
    blockUnipotentAverage u f (u Y * g) = blockUnipotentAverage u f g := by
  let := matrixQuotientHaar_isAddHaarMeasure K a b
  unfold blockUnipotentAverage
  rw [← integral_add_right_eq_self (constantTermIntegrand u f g) (matrixQuotientMap (toAdd Y))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  have hx : x + matrixQuotientMap (toAdd Y) = matrixQuotientMap (matrixLift x + toAdd Y) := by
    rw [reduce_add, matrixQuotientMap_matrixLift]
  dsimp only
  rw [hx, constantTermIntegrand_matrixQuotientMap hf, ofAdd_add, ofAdd_toAdd, map_mul, mul_assoc]
  rfl

end Quotient

section Cover

variable {E : Type v} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {s : RationalGL K r →* E} (U : UnipotentLiftFamily p s)
  (l : upperUnipotent r (Adeles K) →* E) (hl : IsCompatibleBorelLift U l)

include hl in
private theorem lift_move (h : a + b = r) (q : upperUnipotent r (Adeles K))
    (M : Matrix (Fin a) (Fin a) (Adeles K)) (hM : upperLeftBlock h q.val.val * M = 1)
    (X : Matrix (Fin a) (Fin b) (Adeles K)) :
    U.lift h (ofAdd X) * l q = l q * U.lift h (ofAdd (M * X * lowerRightBlock h q.val.val)) := by
  rw [← hl h, ← hl h, ← map_mul, ← map_mul]
  apply congrArg l
  apply Subtype.ext
  exact blockUnipotent_mul_eq_mul_blockUnipotent h q.val
    (hasZeroLowerLeftBlock_of_isUpperTriangular q.property.1 a) M hM X

private def rationalFixed (f : E → ℂ) : Prop :=
  ∀ (q : upperUnipotent r K) (g : E), f (l (rationalUpperUnipotent q) * g) = f g

private def blockFixed (h : a + b = r) (f : E → ℂ) : Prop :=
  ∀ (Y : AdelicBlockUnipotent K a b) (g : E), f (U.lift h Y * g) = f g

include hl in
private theorem periodic_of_fixed (h : a + b = r) {f : E → ℂ} (hf : rationalFixed l f) :
    IsRationallyPeriodic (U.lift h) f := by
  intro C g
  let q : upperUnipotent r K := ⟨blockUnipotent h C, blockUnipotent_mem_upperUnipotent h C⟩
  have he : rationalUpperUnipotent q =
      ⟨blockUnipotent h (C.map (diagonal K)), blockUnipotent_mem_upperUnipotent h _⟩ :=
    Subtype.ext (Langlands.Automorphic.rational_blockUnipotent h C)
  have hh := hf q g
  rw [he] at hh
  rw [← hl h]
  exact hh

include hl in
private theorem rationalFixed_average [CompactSpace (AdeleQuotient K)] (h : a + b = r) {f : E → ℂ} (hf : rationalFixed l f) :
    rationalFixed l (blockUnipotentAverage (U.lift h) f) := by
  intro q g
  obtain ⟨hAu, hDu⟩ := isUnit_det_upperLeftBlock h q.val
    (hasZeroLowerLeftBlock_of_isUpperTriangular q.property.1 a)
  let A := upperLeftBlock h q.val.val
  let D := lowerRightBlock h q.val.val
  have hA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A hAu
  let e := matrixQuotientMulEquiv A⁻¹ A D D⁻¹ hA (Matrix.nonsing_inv_mul A hAu)
    (Matrix.mul_nonsing_inv D hDu) (Matrix.nonsing_inv_mul D hDu)
  have hA' : upperLeftBlock h (rationalUpperUnipotent q).val.val * (A⁻¹).map (diagonal K) = 1 := by
    change A.map (diagonal K) * (A⁻¹).map (diagonal K) = 1
    rw [← Matrix.map_mul, hA, Matrix.map_one _ (map_zero _) (map_one _)]
  unfold blockUnipotentAverage
  rw [← integral_action e (constantTermIntegrand (U.lift h) f g)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  change f (U.lift h (ofAdd (matrixLift x)) * (l (rationalUpperUnipotent q) * g)) =
    constantTermIntegrand (U.lift h) f g (matrixQuotientMap
      ((A⁻¹).map (diagonal K) * matrixLift x * D.map (diagonal K)))
  rw [constantTermIntegrand_matrixQuotientMap (periodic_of_fixed U l hl h hf), ← mul_assoc,
    lift_move U l hl h _ _ hA', mul_assoc, hf]
  rfl

variable [CompactSpace (AdeleQuotient K)]

include hl in
private theorem blockFixed_average {a' b' : ℕ} (h : a + b = r) (h' : a' + b' = r)
    {f : E → ℂ} (hf : blockFixed U h' f) : blockFixed U h' (blockUnipotentAverage (U.lift h) f) := by
  intro Y g
  unfold blockUnipotentAverage
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  let x : upperUnipotent r (Adeles K) :=
    ⟨blockUnipotent h (matrixLift z), blockUnipotent_mem_upperUnipotent h _⟩
  have hA := (isUnit_det_upperLeftBlock h' (x⁻¹).val
    (hasZeroLowerLeftBlock_of_isUpperTriangular (x⁻¹).property.1 a')).1
  have hx : l x = U.lift h (ofAdd (matrixLift z)) := hl h _
  have hm := lift_move U l hl h' x⁻¹ _ (Matrix.mul_nonsing_inv _ hA) (toAdd Y)
  rw [ofAdd_toAdd, map_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, mul_inv_eq_iff_eq_mul] at hm
  unfold constantTermIntegrand
  rw [← hx, ← mul_assoc, hm, mul_assoc, hf]

include hl in
/-- Iterated block averaging gives full upper unitriangular invariance, even for an
arbitrary function invariant under the rational upper unitriangular group. -/
theorem borelConstantTerm_mul_of_rational (f : E → ℂ)
    (hf : ∀ (q : upperUnipotent r K) (g : E), f (l (rationalUpperUnipotent q) * g) = f g)
    (x : upperUnipotent r (Adeles K)) (g : E) :
    borelConstantTerm U f (l x * g) = borelConstantTerm U f g := by
  let step := fun (F : E → ℂ) (k : Fin r) => blockUnipotentAverage
    (U.lift (Nat.sub_add_cancel k.isLt.le)) F
  have fold (L : List (Fin r)) (F : E → ℂ) (hF : rationalFixed l F) {c d : ℕ} (h : c + d = r)
      (h0 : blockFixed U h F ∨ ∃ k ∈ L, k.val = d) : blockFixed U h (L.foldl step F) := by
    induction L generalizing F with
    | nil => exact h0.resolve_right (by simp)
    | cons k L ih =>
      apply ih _ (rationalFixed_average U l hl _ hF)
      rcases h0 with h0 | ⟨i, hi, rfl⟩
      · exact Or.inl (blockFixed_average U l hl _ h h0)
      rcases List.mem_cons.mp hi with rfl | hi
      · have hc : c = r - i.val := by omega
        subst c
        exact Or.inl (average_lift (periodic_of_fixed U l hl _ hF))
      · exact Or.inr ⟨i, hi, rfl⟩
  apply invariant_borelLift_of_block U l hl _ _ x g
  intro c d h
  apply fold _ f hf h
  by_cases hd : d < r
  · exact Or.inr ⟨⟨d, hd⟩, List.mem_finRange _, rfl⟩
  · have hc : c = 0 := by omega
    subst c
    left
    intro Y g
    have hy : Y = 1 := by
      apply toAdd.injective
      ext i
      exact Fin.elim0 i
    rw [hy, map_one, one_mul]

end Cover
end Langlands.Covering.GenuineAutomorphic
