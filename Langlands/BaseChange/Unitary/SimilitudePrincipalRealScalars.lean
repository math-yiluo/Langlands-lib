import Langlands.BaseChange.Unitary.SimilitudeInfiniteRealCoordinates
import Langlands.BaseChange.Unitary.SimilitudePrincipalUnitPowers
import Langlands.BaseChange.Unitary.SimilitudeScalarIdeles
import Langlands.BaseChange.Unitary.SimilitudeUnitLogLattices
import Langlands.Global.NumberFieldAdeleTensorNorm

/-! # Principal scalar coordinates in the two real charts -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3500
set_option maxHeartbeats 600000

open AlgebraicGeometry CategoryTheory NumberField _root_.Algebra
open scoped CategoryTheory.MonObj NNReal NumberField TensorProduct

namespace Langlands.BaseChange.Unitary

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme Langlands.Shimura
open private baseCoordinates_apply upperCoordinates_apply upperFactorPoints_apply
  realSplitAt baseRealFactor baseRealFactor_scalar productFunctions_ext
  from Langlands.BaseChange.Unitary.SimilitudeInfiniteRealCoordinates

section PositiveCoordinates

variable {E J : Type} [Field E] [IsTotallyReal E] (e : J ≃ NumberField.InfinitePlace E)

/-- The positive embeddings of an integer unit, in the chosen real-place order. -/
def similitudePositiveUnitCoordinates (u : totallyPositiveIntegerUnits E) : SimilitudeArchScalars J :=
  fun j => (Nonneg.unitsEquivPos ℝ).symm
    ⟨(e j).embedding_of_isReal (IsTotallyReal.isReal (e j)) ((u : (𝓞 E)ˣ) : E),
      (mem_totallyPositiveIntegerUnits E u.val).mp u.property (e j)⟩

@[simp] theorem similitudePositiveUnitCoordinates_val (u : totallyPositiveIntegerUnits E) (j : J) :
    ((similitudePositiveUnitCoordinates e u j : ℝ≥0) : ℝ) =
      (e j).embedding_of_isReal (IsTotallyReal.isReal (e j)) ((u : (𝓞 E)ˣ) : E) := rfl

/-- A positive real embedding agrees with its infinite-place absolute value. -/
theorem similitudePositiveUnitCoordinates_eq_abs (u : totallyPositiveIntegerUnits E) (j : J) :
    ((similitudePositiveUnitCoordinates e u j : ℝ≥0) : ℝ) = (e j) ((u : (𝓞 E)ˣ) : E) := by
  rw [similitudePositiveUnitCoordinates_val, ← InfinitePlace.norm_embedding_of_isReal
    (IsTotallyReal.isReal (e j)), Real.norm_eq_abs, abs_of_pos
      ((mem_totallyPositiveIntegerUnits E u.val).mp u.property (e j))]

end PositiveCoordinates

variable {k M L B : Type}
  [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "I" => NumberField.InfinitePlace k
local notation "C" v => NumberField.InfinitePlace.Completion v
local notation "Aᵥ" => fun v : I => CommAlgCat.of k (C v)
local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "iG" => AlgebraInvolution.SchemeModel.scalarTorus D.basis D.involution.involution

omit [IsTotallyReal k] in
private theorem infiniteEval_infinite (J : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffine J.X.left] (p : AdelicGroupPoints k J) (v : I) :
    J.affinePointsEval Aᵥ v (infinite k J p) =
      J.affinePointMap (CommAlgCat.ofHom (adeleInfiniteEvaluation k v)) p := by
  exact DFunLike.congr_fun (J.affinePointMap_comp
    (CommAlgCat.ofHom (AlgHom.fst k (InfiniteAdeles k) (FiniteAdeles k)))
    (CommAlgCat.ofHom (Pi.evalAlgHom k (fun w : I => C w) v))).symm p

private theorem unitGroundPointsEquiv_map
    {A A' : Type} [CommRing A] [CommRing A'] [Algebra k A] [Algebra k A']
    (a : A →ₐ[k] A') (x : (H).affinePoints (CommAlgCat.of k A)) :
    AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of k A')
        ((H).affinePointMap (CommAlgCat.ofHom a) x) =
      (G).affinePointMap (CommAlgCat.ofHom
        ((Algebra.TensorProduct.lTensor (S := L) L a).restrictScalars k))
        (AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of k A) x) := by
  let e := affinePointsBaseChangeMulEquiv k L (L ⊗[k] A') G
  apply e.injective
  change e (e.symm _) = e _
  rw [MulEquiv.apply_symm_apply]
  change _ = affinePointsBaseChangeMulEquiv k L (L ⊗[k] A') G _
  rw [← affinePointsBaseChangeMulEquiv_naturality]
  have h := AffineWeil.pointsEquiv_naturality k L (AffineWeil.unitBaseChange k L G) a x
  simpa only [AffineWeil.unitGroundPointsEquiv, MulEquiv.trans_apply, MulEquiv.apply_symm_apply]
    using! h

/-- A principal totally positive base unit has scalar coordinates given by its real
embeddings and identity coordinates on the compact factors. -/
theorem similitudeBaseRealCoordinates_principalIntegerUnit (u : totallyPositiveIntegerUnits k) :
    similitudeBaseRealCoordinates D (infinite k G
        (similitudeBaseScalarIdeles iG (principalIntegerUnit k u.val))) =
      (similitudePositiveUnitCoordinates (Equiv.refl I) u, 1) := by
  apply productFunctions_ext
  intro v
  rw [baseCoordinates_apply, infiniteEval_infinite]
  change _ = (similitudePositiveUnitCoordinates (Equiv.refl I) u v, 1)
  change baseRealFactor D v ((G).affinePointMap (CommAlgCat.ofHom (adeleInfiniteEvaluation k v))
    (similitudeScalarCoefficientPoint iG (CommAlgCat.of k (Adeles k)) (principalIntegerUnit k u.val))) = _
  rw [similitudeScalarCoefficientPoint_naturality]
  apply baseRealFactor_scalar D
  erw [MulEquiv.apply_symm_apply, similitudePositiveUnitCoordinates_val]
  change (InfinitePlace.Completion.extensionEmbedding v (algebraMap k (C v) (u.val : k))).re =
    v.embedding_of_isReal (IsTotallyReal.isReal v) (u.val : k)
  rw [← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply (IsTotallyReal.isReal v),
    Complex.ofReal_re]
  exact InfinitePlace.Completion.extensionEmbeddingOfIsReal_coe (IsTotallyReal.isReal v)
    (WithAbs.toAbs v.1 (u.val : k))

/-- The positive scalar coordinates of a principal upper unit are its real
embeddings ordered by the split tensors in the restricted chart. -/
theorem similitudeRestrictedRealCoordinates_principalIntegerUnit [IsTotallyReal L]
    (u : totallyPositiveIntegerUnits L) :
    similitudeRestrictedRealCoordinates D (infinite k H
        (similitudeRestrictedScalarIdeles L iG (principalIntegerUnit L u.val))) =
      (similitudePositiveUnitCoordinates (splitInfinitePlaceEquiv fun v => (D.realSplit v).choose) u, 1) := by
  apply productFunctions_ext
  rintro ⟨v, s⟩
  rw [upperCoordinates_apply, upperFactorPoints_apply, infiniteEval_infinite,
    unitGroundPointsEquiv_map]
  change baseRealFactor D v ((G).affinePointMap (CommAlgCat.ofHom (realSplitAt D v s))
    ((G).affinePointMap _ (AffineWeil.unitGroundPointsEquiv k L G (CommAlgCat.of k (Adeles k))
      (similitudeRestrictedScalarIdeles L iG (diagonalUnits L (integerUnitToField L u.val)))))) = _
  rw [similitudeRestrictedScalarIdeles_diagonalUnits_tensor,
    similitudeScalarCoefficientPoint_naturality, similitudeScalarCoefficientPoint_naturality]
  change _ = (similitudePositiveUnitCoordinates (splitInfinitePlaceEquiv fun w => (D.realSplit w).choose) u (v, s), 1)
  apply baseRealFactor_scalar D
  erw [MulEquiv.apply_symm_apply, similitudePositiveUnitCoordinates_val]
  change (InfinitePlace.Completion.extensionEmbedding v
    (realSplitAt D v s ((u.val : L) ⊗ₜ[k] (adeleInfiniteEvaluation k v) 1))).re = _
  erw [map_one]
  change (InfinitePlace.Completion.extensionEmbedding v
    ((D.realSplit v).choose (1 ⊗ₜ[k] (u.val : L)) s)).re = _
  rw [← InfinitePlace.Completion.extensionEmbeddingOfIsReal_apply (IsTotallyReal.isReal v),
    Complex.ofReal_re, splitInfinitePlaceEquiv_apply]
  exact realEmbedding_splitInfinitePlace v (IsTotallyReal.isReal v) (D.realSplit v).choose s
    (u.val : L) (IsTotallyReal.isReal _)

end Langlands.BaseChange.Unitary
