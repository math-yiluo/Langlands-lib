import Langlands.Representation.Aubert.Connected.StandardCell
import Langlands.Representation.Aubert.General.RationalFiniteLengthDuality
import Langlands.BruhatTits.SpecialCompact.SmallSubgroupPredicates

/-! # Haar factors for a pair of opposite open cells -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
universe u

namespace Langlands.Aubert.General.RationalPointFamily
open GroupScheme BruhatTits.SpecialCompact
open Langlands.AlgebraicGeometry.PointTopology

/-- Volume in the ambient group, with the Borel measurable structure. -/
def ambientCellVolume {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] (L : OpenSubgroup H) : ℂ :=
  letI : MeasurableSpace H := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  ((Measure.haar (L : Set H)).toReal : ℂ)

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  (hG : IsConnectedReductive G) (i : T.toGrp ⟶ G)
  (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)

attribute [local instance] rationalFaceFieldT2 rationalFaceAffine rationalFaceTopology
local notation "z" => standardCocharacterForDuality i ν standardCocharacter hG hi hν

/-- A compact open level with the ordered factorization by intersections
with the opposite radical, Levi and standard radical. -/
def IsCellWeightLevel (I : Finset (SimpleRoot i ν)) (L : OpenSubgroup (RationalPoint k G.X)) : Prop :=
  IsCompact (L : Set (RationalPoint k G.X)) ∧
    HasIwahoriIntersectionDecomposition L.toSubgroup (levi i ν I) (unipotent i ν I)
      (oppositeUnipotent i (z I).val)

variable [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)]

/-- Product of the Haar denominators in the two open-cell units, evaluated
on the same compact open level. -/
def cellVolumeProduct (I : Finset (SimpleRoot i ν)) (L : OpenSubgroup (RationalPoint k G.X)) : ℂ :=
  letI : MeasurableSpace (unipotent i ν I) := borel _
  haveI : BorelSpace (unipotent i ν I) := ⟨rfl⟩
  haveI : LocallyCompactSpace (unipotent i ν I) :=
    (canonicalStandardUnipotent_isClosed hG i ν hi hν I).locallyCompactSpace
  letI : MeasurableSpace (oppositeUnipotent i (z I).val) := borel _
  haveI : BorelSpace (oppositeUnipotent i (z I).val) := ⟨rfl⟩
  haveI : LocallyCompactSpace (oppositeUnipotent i (z I).val) :=
    (isClosed_oppositeUnipotent_localField i (z I).val).locallyCompactSpace
  oppositeCellVolume (U := unipotent i ν I) Measure.haar L *
    oppositeCellVolume (U := oppositeUnipotent i (z I).val) Measure.haar L

/-- The ambient volume divided by the weighted radical volume product should
give conjugation-compatible volumes on the Levi intersections. -/
def HasBalancedCellWeights (h : Finset (SimpleRoot i ν) → ℂ) : Prop :=
  (∀ I, h I ≠ 0) ∧
  ∀ (I J : Finset (SimpleRoot i ν)) (n : Group.RelativeWeyl.normalizer (torusPoints i)),
    (∀ x, x ∈ levi i ν I ↔ n.val * x * n.val⁻¹ ∈ levi i ν J) →
    ∀ (L R : OpenSubgroup (RationalPoint k G.X)),
      IsCellWeightLevel hG i ν hi hν I L → IsCellWeightLevel hG i ν hi hν J R →
      (∀ x ∈ levi i ν I, x ∈ L ↔ n.val * x * n.val⁻¹ ∈ R) →
      h I * cellVolumeProduct hG i ν hi hν I L * ambientCellVolume R =
        h J * cellVolumeProduct hG i ν hi hν J R * ambientCellVolume L

/-- The denominators of both cell units admit simultaneous nonzero scalar
corrections compatible with all normalizer conjugacies of standard Levis. -/
def RationalCellWeightsStatement : Prop :=
  ∀ (k : Type u) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    (G : GroupScheme (Spec (CommRingCat.of k))) (hG : IsConnectedReductive G)
    [IsAffineHom G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of k))) (i : T.toGrp ⟶ G)
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    [LocallyCompactSpace (RationalPoint k G.X)] [NonarchimedeanGroup (RationalPoint k G.X)],
    ∃ h : Finset (SimpleRoot i ν) → ℂ, HasBalancedCellWeights hG i ν hi hν h

end Langlands.Aubert.General.RationalPointFamily
