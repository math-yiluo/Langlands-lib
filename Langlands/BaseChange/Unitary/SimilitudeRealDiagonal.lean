import Langlands.BaseChange.Unitary.SimilitudeInfiniteRealCoordinates
import Langlands.Global.PositiveRealTorusCurve

/-! # The real diagonal scalar subgroup -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 3000

open AlgebraicGeometry CategoryTheory NumberField Opposite
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.BaseChange.Unitary

open Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.PositiveRealTorus Langlands.GroupScheme Langlands.Shimura _root_.Algebra

section ScalarTorus

variable (k : Type) [Field k]

local notation "R₀" => CommRingCat.of k
local notation "T" => Gm (Spec R₀)
local notation "e" => splitTorus.gmIso (Spec R₀)

private theorem scalarCoordinates {A : Type} [CommRing A] [Algebra k A]
    (x : GroupScheme.affinePoints (T).toGrp (CommAlgCat.of k A)) :
    coordinates k PUnit T e A x PUnit.unit = Gm.affineUnitsEquiv R₀ (CommAlgCat.of k A) x := by
  let Z := (algSpec R₀).obj (op (CommAlgCat.of k A))
  have h : splitTorus.pointsEquiv PUnit Z (x ≫ (e).hom.hom.hom) PUnit.unit =
      Gm.pointsEquiv (Spec R₀) Z x := by
    unfold splitTorus.gmIso
    rw [isoOfPointModels_hom]
    · rfl
    · intro Z Z' f y
      funext i
      change Gm.pointsEquiv _ _ (f ≫ y) = _
      rw [Gm.pointsEquiv_naturality]
      rfl
    · intro Z Z' f y
      exact splitTorus.pointsEquiv_naturality PUnit f y
  change Units.map _ (splitTorus.pointsEquiv PUnit Z (x ≫ (e).hom.hom.hom) PUnit.unit) =
    Units.map _ (Gm.pointsEquiv (Spec R₀) Z x)
  rw [h]

variable [NumberField k]

/-- A positive real unit as a point of the intrinsic positive subgroup of `𝔾ₘ`. -/
def positiveScalarPoint (r : ℝ≥0ˣ) : intrinsicSubgroup k T :=
  ⟨full k PUnit T e (fun _ => r), (subgroup_eq_intrinsicSubgroup k PUnit T e).le ⟨_, rfl⟩⟩

private theorem positiveScalarPoint_surjective : Function.Surjective (positiveScalarPoint k) := by
  intro a
  obtain ⟨x, hx⟩ := (mem_subgroup_iff k PUnit T e a.val).mp
    ((subgroup_eq_intrinsicSubgroup k PUnit T e).ge a.property)
  refine ⟨x PUnit.unit, Subtype.ext ?_⟩
  change full k PUnit T e (fun _ => x PUnit.unit) = a.val
  rw [← hx]

private theorem positiveScalarPoint_infinite (r : ℝ≥0ˣ) :
    Gm.affineUnitsEquiv R₀ (CommAlgCat.of k (InfiniteAdeleRing k))
      (infinite k (T).toGrp (positiveScalarPoint k r).val) = PositiveRealIdeles.infinite k r := by
  rw [← scalarCoordinates]
  change coordinates k PUnit T e _ (infinite k (T).toGrp (full k PUnit T e (fun _ => r)))
    PUnit.unit = _
  rw [infinite_full, MulEquiv.apply_symm_apply]

end ScalarTorus

variable {k M L B : Type}
  [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "I" => NumberField.InfinitePlace k
local notation "A∞" => CommAlgCat.of k (InfiniteAdeleRing k)
local notation "T" => Gm (Spec (CommRingCat.of k))
local notation "G" => globalSimilitudeGroup D.basis D.involution.involution
local notation "H" => restrictedSimilitudeGroup D.basis D.involution.involution L
local notation "iG" => AlgebraInvolution.SchemeModel.scalarTorus D.basis D.involution.involution
local notation "iH" => restrictedScalarTorus D.basis D.involution.involution L
local notation "j" => AffineWeil.unit k L G

private theorem basePositiveScalar_coordinates (r : ℝ≥0ˣ) :
    similitudeBaseRealCoordinates D
      (infinite k G (positivePointMap k G T iG (positiveScalarPoint k r))) = ((fun _ => r), 1) := by
  rw [positivePointMap_apply, infinite_map']
  apply similitudeBaseRealCoordinates_scalar D
  intro v
  rw [positiveScalarPoint_infinite]
  change (InfinitePlace.Completion.extensionEmbedding v
    (PositiveRealIdeles.realEmbedding k v (r : ℝ≥0))).re = (r : ℝ≥0)
  rw [PositiveRealIdeles.extensionEmbedding_realEmbedding, Complex.ofReal_re]

/-- In the base chart the positive diagonal has constant scalar coordinate and
identity compact coordinate. -/
theorem similitudeBaseRealCoordinates_diagonal :
    Set.range (fun a => similitudeBaseRealCoordinates D
      (infinite k G (positivePointMap k G T iG a))) =
      Set.range (fun r : ℝ≥0ˣ => ((fun _ : I => r), (1 : SimilitudeArchCompact I n))) := by
  rw [← (positiveScalarPoint_surjective k).range_comp]
  exact congrArg Set.range (funext (basePositiveScalar_coordinates D))

private theorem restrictedPositiveScalar_coordinates (r : ℝ≥0ˣ) :
    similitudeRestrictedRealCoordinates D
      (infinite k H (positivePointMap k H T iH (positiveScalarPoint k r))) =
      ((fun _ => r), 1) := by
  have h : infinite k H (positivePointMap k H T iH (positiveScalarPoint k r)) =
      (G).affinePointsTarget j A∞
        (infinite k G (positivePointMap k G T iG (positiveScalarPoint k r))) := by
    simp only [positivePointMap_apply, infinite_map', affinePointsTarget_apply,
      restrictedScalarTorus, Grp.comp_hom_hom, Category.assoc]
  rw [h, similitudeRestrictedRealCoordinates_unit, basePositiveScalar_coordinates]
  rfl

/-- The unit of restriction carries the positive diagonal onto the positive
diagonal in the restricted chart. -/
theorem similitudeRestrictedRealCoordinates_diagonal :
    Set.range (fun a => similitudeRestrictedRealCoordinates D
      (infinite k H (positivePointMap k H T iH a))) =
      Set.range (fun r : ℝ≥0ˣ =>
        ((fun _ : I × Fin l => r), (1 : SimilitudeArchCompact (I × Fin l) n))) := by
  rw [← (positiveScalarPoint_surjective k).range_comp]
  exact congrArg Set.range (funext (restrictedPositiveScalar_coordinates D))

end Langlands.BaseChange.Unitary
