import Langlands.Representation.Aubert.General.LocalFieldProductLeviGrothendieck
import Langlands.Representation.Aubert.General.LocalFieldMatrixInductionCommutationProof
import Langlands.Representation.Parabolic.LocalFieldRefinedJacquetTensorProof
import Langlands.AllField.Representation.Parabolic.RefinedInductionTensorProof

/-! The unadjusted Aubert operator on a positive binary induction product. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open CategoryTheory
open scoped TensorProduct

namespace Langlands.Aubert.General.RationalPointFamily.GL

open GeneralLinear Geometric SmoothRep Parabolic
open SmoothRep.FiniteLengthGrothendieckGroup
open AllFieldBZ (LocalFieldPackage)
open AllFieldBZ.LocalFieldPackage.TopologicalData (binaryPairFamilyFunctor)

universe u v

variable {F : Type u} [Field F] (T : LocalFieldData F)

private theorem refinedTensorIso {n : ℕ} (B : BlockShape n) (S : BlockRefinement B)
    (A : letI := T.topology
      ∀ i, SmoothRep.{0, u, max (u + 1) v} ℂ (GeneralLinear (B.size i) F)) :
    letI := T.topology
    Nonempty ((T.normalizedRefinedInductionFunctor B S).obj
      ((T.normalizedRefinedJacquetFunctor B S).obj
        (FiniteTensor.externalSmoothObject A)) ≅
      FiniteTensor.externalSmoothObject (fun i =>
        (T.normalizedParabolicInductionFunctor (S i)).obj
          ((T.normalizedJacquetFunctor (S i)).obj (A i)))) := by
  let := T.topology
  let := T.leviTopologicalGroup B
  let J : AllField.Parabolic.RefinedInductionTensor.Factors.{u, max (u + 1) v} F T B S :=
    fun i => (T.normalizedJacquetFunctor (S i)).obj (A i)
  let e : (T.normalizedRefinedJacquet B S
      (FiniteTensor.external fun i => (A i).representation)).Equiv
      (AllField.Parabolic.RefinedInductionTensor.inducingRepresentation F T B S J) :=
    (RefinedJacquetTensor.localFieldRefinedJacquetTensor F T n B S fun i => (A i).obj).some.val
  let eI : (T.normalizedRefinedInduced B S (T.normalizedRefinedJacquet B S
      (FiniteTensor.external fun i => (A i).representation))).Equiv
      (AllField.Parabolic.RefinedInductionTensor.refinedRepresentation F T B S J) :=
    Induction.smoothInducedEquiv (refinedParabolic F B S)
      (twistEquiv (T.refinedParabolicHalfModulus B S)
        (Representation.Equiv.mk e.toLinearEquiv
          (fun q => e.isIntertwining' (refinedLeviProjection F B S q))))
  exact ⟨SmoothRep.mkIso (eI.trans (AllField.Parabolic.refinedInductionTensor F T n B S J).some.val)⟩

private def ambientTerm {n : ℕ} (h : LocalFieldMatrixParabolicExactLength.{u, v} T n)
    (B : BlockShape n) :
    letI := T.topology
    GeneralLinear.FiniteLengthGrothendieckGroup.{max (u + 1) v, u} n F →ₗ[ℤ]
      GeneralLinear.FiniteLengthGrothendieckGroup.{max (u + 1) v, u} n F :=
  letI := T.topology
  (map (T.normalizedParabolicInductionFunctor B) (h B).1 (h B).2.1).comp
    (map (T.normalizedJacquetFunctor B) (h B).2.2.1 (h B).2.2.2)

private def refinedTerm {n : ℕ} (B : BlockShape n)
    (h : LocalFieldMatrixRefinementExactLength.{u, v} T B) (S : BlockRefinement B) :
    letI := T.topology
    B.FiniteLengthGrothendieckGroup.{max (u + 1) v, u} F →ₗ[ℤ]
      B.FiniteLengthGrothendieckGroup.{max (u + 1) v, u} F :=
  letI := T.topology
  (map (T.normalizedRefinedInductionFunctor B S) (h S).1 (h S).2.1).comp
    (map (T.normalizedRefinedJacquetFunctor B S) (h S).2.2.1 (h S).2.2.2)

private theorem ambientTerm_ofObject {n : ℕ} (h : LocalFieldMatrixParabolicExactLength.{u, v} T n)
    (B : BlockShape n) :
    letI := T.topology
    ∀ A : FiniteLengthObject.{0, u, max (u + 1) v} ℂ (GeneralLinear n F),
      let J := (T.normalizedJacquetFunctor B).obj A.val
      let I := (T.normalizedParabolicInductionFunctor B).obj J
      ∀ hI : I.HasFiniteLength, ambientTerm T h B (ofObject A) = ofObject ⟨I, hI⟩ := by
  let := T.topology
  intro A J I hI
  change map (T.normalizedParabolicInductionFunctor B) (h B).1 (h B).2.1
      (map (T.normalizedJacquetFunctor B) (h B).2.2.1 (h B).2.2.2
        (ofRepresentation A.val A.property)) = ofRepresentation I hI
  simp only [map_ofRepresentation, I, J]

private theorem refinedTensor_eq_class {n : ℕ} (B : BlockShape n) (S : BlockRefinement B) :
    letI := T.topology
    ∀ (X : ∀ i, SmoothRep.{0, u, max (u + 1) v} ℂ (GeneralLinear (B.size i) F)),
      let U := (T.normalizedRefinedInductionFunctor B S).obj
        ((T.normalizedRefinedJacquetFunctor B S).obj (FiniteTensor.externalSmoothObject X))
      let V := FiniteTensor.externalSmoothObject (fun i =>
        (T.normalizedParabolicInductionFunctor (S i)).obj
          ((T.normalizedJacquetFunctor (S i)).obj (X i)))
      ∀ (hU : U.HasFiniteLength) (hV : V.HasFiniteLength),
        ofRepresentation U hU = ofRepresentation V hV := by
  let := T.topology
  intro X U V hU hV
  obtain ⟨e⟩ := refinedTensorIso.{u, v} T B S X
  exact ofObject_eq_of_iso (A := ⟨U, hU⟩) (B := ⟨V, hV⟩) e

private theorem class_eq_of_eq {G : Type u} [Group G] [TopologicalSpace G]
    {U V : SmoothRep.{0, u, v} ℂ G} (e : U = V) (hU : U.HasFiniteLength) (hV : V.HasFiniteLength) :
    ofRepresentation U hU = ofRepresentation V hV := by
  subst V
  rfl

private theorem refinedBinaryTensor_eq_class {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (S : BlockRefinement (BlockShape.binary a b ha hb)) :
    letI := T.topology
    ∀ (A : SmoothRep.{0, u, max (u + 1) v} ℂ (GeneralLinear a F))
      (C : SmoothRep.{0, u, max (u + 1) v} ℂ (GeneralLinear b F)),
      let B := BlockShape.binary a b ha hb
      let L := (localFieldBinaryLeviTensorFunctor.{u, v} T ha hb).obj (A, C)
      let U := (T.normalizedRefinedInductionFunctor B S).obj
        ((T.normalizedRefinedJacquetFunctor B S).obj L)
      let A' := (T.normalizedParabolicInductionFunctor (S (0 : Fin 2))).obj
        ((T.normalizedJacquetFunctor (S (0 : Fin 2))).obj A)
      let C' := (T.normalizedParabolicInductionFunctor (S (1 : Fin 2))).obj
        ((T.normalizedJacquetFunctor (S (1 : Fin 2))).obj C)
      let V := (localFieldBinaryLeviTensorFunctor.{u, v} T ha hb).obj (A', C')
      ∀ (hU : U.HasFiniteLength) (hV : V.HasFiniteLength),
        ofRepresentation U hU = ofRepresentation V hV := by
  let := T.topology
  let : TopologicalSpace (LocalFieldPackage.ofField F).Carrier := T.topology
  intro A C B L U A' C' V hU hV
  let P := binaryPairFamilyFunctor.{u, max (u + 1) v} (F := LocalFieldPackage.ofField F) T ha hb
  let X := P.obj (A, C)
  let I i := (T.normalizedParabolicInductionFunctor (S i)).obj
    ((T.normalizedJacquetFunctor (S i)).obj (X i))
  have hFamily : I = P.obj (A', C') := by
    funext i
    fin_cases i <;> rfl
  let V' := FiniteTensor.externalSmoothObject I
  have hEq : V' = V := congrArg FiniteTensor.externalSmoothObject hFamily
  have hV' : V'.HasFiniteLength := hEq.symm ▸ hV
  exact (refinedTensor_eq_class.{u, v} T B S X hU hV').trans (class_eq_of_eq hEq hV' hV)

private theorem binaryRefinedTerm_objects {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ n, LocalFieldMatrixParabolicExactLength.{u, v} T n)
    (hr : LocalFieldMatrixRefinementExactLength.{u, v} T (BlockShape.binary a b ha hb))
    (S : BlockRefinement (BlockShape.binary a b ha hb)) :
    letI := T.topology
    ∀ (A : FiniteLengthObject.{0, u, max (u + 1) v} ℂ (GeneralLinear a F))
      (C : FiniteLengthObject.{0, u, max (u + 1) v} ℂ (GeneralLinear b F)),
      let f := localFieldBinaryLeviTensorMap.{u, v} T ha hb
      refinedTerm T (BlockShape.binary a b ha hb) hr S (f (ofObject A ⊗ₜ[ℤ] ofObject C)) =
        f (ambientTerm T (h a) (S (0 : Fin 2)) (ofObject A) ⊗ₜ[ℤ]
          ambientTerm T (h b) (S (1 : Fin 2)) (ofObject C)) := by
  let := T.topology
  intro A C f
  let S₀ := S (0 : Fin 2)
  let S₁ := S (1 : Fin 2)
  let J₀ := (T.normalizedJacquetFunctor S₀).obj A.val
  let J₁ := (T.normalizedJacquetFunctor S₁).obj C.val
  let I₀ := (T.normalizedParabolicInductionFunctor S₀).obj J₀
  let I₁ := (T.normalizedParabolicInductionFunctor S₁).obj J₁
  have hI₀ : I₀.HasFiniteLength := (h a S₀).1 J₀ ((h a S₀).2.2.1 A.val A.property)
  have hI₁ : I₁.HasFiniteLength := (h b S₁).1 J₁ ((h b S₁).2.2.1 C.val C.property)
  have h0 : ambientTerm T (h a) (S (0 : Fin 2)) (ofObject A) =
      ofObject (⟨I₀, hI₀⟩ : FiniteLengthObject ℂ (GeneralLinear a F)) :=
    ambientTerm_ofObject T (h a) S₀ A hI₀
  have h1 : ambientTerm T (h b) (S (1 : Fin 2)) (ofObject C) =
      ofObject (⟨I₁, hI₁⟩ : FiniteLengthObject ℂ (GeneralLinear b F)) :=
    ambientTerm_ofObject T (h b) S₁ C hI₁
  dsimp only [f]
  rw [h0, h1, localFieldBinaryLeviTensorMap_objects, localFieldBinaryLeviTensorMap_objects]
  simp only [refinedTerm, LinearMap.comp_apply, map_ofRepresentation]
  exact refinedBinaryTensor_eq_class.{u, v} T ha hb S A.val C.val _ _

private theorem binaryRefinedTerm {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ n, LocalFieldMatrixParabolicExactLength.{u, v} T n)
    (hr : LocalFieldMatrixRefinementExactLength.{u, v} T (BlockShape.binary a b ha hb))
    (S : BlockRefinement (BlockShape.binary a b ha hb)) :
    letI := T.topology
    let f := localFieldBinaryLeviTensorMap.{u, v} T ha hb
    (refinedTerm T (BlockShape.binary a b ha hb) hr S).comp f =
      f.comp (TensorProduct.map (ambientTerm T (h a) (S (0 : Fin 2))) (ambientTerm T (h b) (S (1 : Fin 2)))) := by
  let := T.topology
  intro f
  apply TensorProduct.ext
  apply bilinear_ext
  exact binaryRefinedTerm_objects T ha hb h hr S

private theorem binaryAlternatingTensor {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ n, LocalFieldMatrixParabolicExactLength.{u, v} T n)
    (hr : LocalFieldMatrixRefinementExactLength.{u, v} T (BlockShape.binary a b ha hb)) :
    letI := T.topology
    ∀ (x : GeneralLinear.FiniteLengthGrothendieckGroup.{max (u + 1) v, u} a F)
      (y : GeneralLinear.FiniteLengthGrothendieckGroup.{max (u + 1) v, u} b F),
      let f := localFieldBinaryLeviTensorMap.{u, v} T ha hb
      localFieldMatrixRefinedAlternatingOperator T (BlockShape.binary a b ha hb) hr
        (f (x ⊗ₜ[ℤ] y)) =
        f (localFieldMatrixAlternatingOperator T a (h a) x ⊗ₜ[ℤ]
          localFieldMatrixAlternatingOperator T b (h b) y) := by
  let := T.topology
  let B := BlockShape.binary a b ha hb
  intro x y f
  let _ : Fintype (BlockShape a) := Fintype.ofFinite _
  let _ : Fintype (BlockShape b) := Fintype.ofFinite _
  let _ : Fintype (BlockRefinement B) := Fintype.ofFinite _
  let g (p : BlockShape a × BlockShape b) :=
    ((-1 : ℤ) ^ (a - p.1.length) * (-1 : ℤ) ^ (b - p.2.length)) •
      f (ambientTerm T (h a) p.1 x ⊗ₜ[ℤ] ambientTerm T (h b) p.2 y)
  have hProd : f (localFieldMatrixAlternatingOperator T a (h a) x ⊗ₜ[ℤ]
      localFieldMatrixAlternatingOperator T b (h b) y) = ∑ p : BlockShape a × BlockShape b, g p := by
    unfold localFieldMatrixAlternatingOperator
    rw [Fintype.sum_prod_type]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, TensorProduct.sum_tmul,
      TensorProduct.tmul_sum, map_sum, TensorProduct.smul_tmul_smul, map_smul, g, ambientTerm]
    rw [Finset.sum_comm]
  rw [hProd]
  unfold localFieldMatrixRefinedAlternatingOperator
  simp only [LinearMap.sum_apply, LinearMap.smul_apply]
  change (∑ S : BlockRefinement B, (-1 : ℤ) ^ refinementSignExponent B S •
    refinedTerm T B hr S (f (x ⊗ₜ[ℤ] y))) = _
  let e : BlockRefinement B ≃ (BlockShape a × BlockShape b) :=
    piFinTwoEquiv (fun i : Fin 2 => BlockShape (B.size i))
  apply Fintype.sum_equiv e
  intro S
  have hTerm := LinearMap.congr_fun (binaryRefinedTerm T ha hb h hr S) (x ⊗ₜ[ℤ] y)
  simp only [LinearMap.comp_apply] at hTerm
  rw [hTerm]
  change ((-1 : ℤ) ^ refinementSignExponent B S) • _ =
    ((-1 : ℤ) ^ (a - (S (0 : Fin 2)).length) * (-1 : ℤ) ^ (b - (S (1 : Fin 2)).length)) • _
  congr 1
  change (-1 : ℤ) ^ (∑ i : Fin 2, (B.size i - (S i).length)) = _
  rw [Fin.sum_univ_two, pow_add]
  rfl

/-- The unadjusted alternating operator preserves homogeneous multiplication
of two positive-rank exact Grothendieck classes. -/
theorem localFieldMatrixAlternating_binaryProduct_positive {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (h : ∀ n, LocalFieldMatrixParabolicExactLength.{u, v} T n)
    (hx : LocalFieldBinaryProductExactLengthStatement.{u, max (u + 1) v}) :
    letI := T.topology
    ∀ (x : GeneralLinear.FiniteLengthGrothendieckGroup.{max (u + 1) v, u} a F)
      (y : GeneralLinear.FiniteLengthGrothendieckGroup.{max (u + 1) v, u} b F),
      let p := LocalFieldGraded.binaryProduct (K := LocalFieldPackage.ofField F) T hx a b
      let d n := localFieldMatrixAlternatingOperator T n (h n)
      d (a + b) (p x y) = p (d a x) (d b y) := by
  let := T.topology
  intro x y p d
  let B := BlockShape.binary a b ha hb
  obtain ⟨_, hr, hc⟩ := localFieldMatrixInductionCommutation.{u, v} F T (a + b) B
  let i := map (T.normalizedParabolicInductionFunctor B) (h (a + b) B).1 (h (a + b) B).2.1
  let f := localFieldBinaryLeviTensorMap.{u, v} T ha hb
  have hClass x y : i (f (x ⊗ₜ[ℤ] y)) = p x y :=
    LinearMap.congr_fun (localFieldBinaryLeviTensorMap_induced T ha hb (h (a + b)) hx) (x ⊗ₜ[ℤ] y)
  calc
    _ = d (a + b) (i (f (x ⊗ₜ[ℤ] y))) := congrArg (d (a + b)) (hClass x y).symm
    _ = i (localFieldMatrixRefinedAlternatingOperator T B hr (f (x ⊗ₜ[ℤ] y))) :=
      LinearMap.congr_fun hc (f (x ⊗ₜ[ℤ] y))
    _ = i (f (d a x ⊗ₜ[ℤ] d b y)) := congrArg i (binaryAlternatingTensor T ha hb h hr x y)
    _ = _ := hClass _ _

end Langlands.Aubert.General.RationalPointFamily.GL
