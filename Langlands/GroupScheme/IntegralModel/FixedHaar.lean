import Langlands.GroupScheme.IntegralModel.LocalIntegralSeparation
import Langlands.GroupScheme.IntegralModel.LocalCompactPoints
import Langlands.GroupScheme.Rational.FixedTopology
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof

/-! # Haar normalization on fixed points by an integral model -/

set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory MeasureTheory TopologicalSpace Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.GroupScheme.IntegralModel

open Langlands.AlgebraicGeometry.PointTopology

universe u
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffine G.X.left] (M : IntegralModel ↥𝒪[k] k G)
  (L : Type u) [Field L] [Algebra k L] [IsGalois k L] [TopologicalSpace L]
  (h : IsInducing (algebraMap k L))

local notation "B" => G.affinePoints (CommAlgCat.of k L)
local notation "F" => GaloisPoint.fixedSubgroup k L G
local notation "e" => GaloisPoint.rationalFixedHomeomorph k L G h
local instance : TopologicalSpace B := G.affinePointsTopologicalSpace _
local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology k G.X

/-- The integral subgroup in Galois-fixed coordinates. -/
def fixedIntegral : OpenSubgroup F :=
  OpenSubgroup.comap (e).symm.toMonoidHom (e).symm.continuous
    ⟨M.integralPoints, M.isOpen_integralPoints_localField⟩

@[simp] theorem mem_fixedIntegral (x : rationalPoints G) :
    e x ∈ M.fixedIntegral L h ↔ x ∈ M.integralPoints := by
  change (e).symm (e x) ∈ M.integralPoints ↔ _
  rw [(e).symm_apply_apply]

theorem fixedIntegral_compact : IsCompact (M.fixedIntegral L h : Set F) :=
  (e).symm.toHomeomorph.isCompact_preimage.mpr M.isCompact_integralPoints_localField

/-- The compact open subgroup as a normalization set for Haar measure. -/
def fixedIntegralCompact : PositiveCompacts F where
  carrier := M.fixedIntegral L h
  isCompact' := M.fixedIntegral_compact L h
  interior_nonempty' := by
    rw [(M.fixedIntegral L h).isOpen.interior_eq]
    exact ⟨1, (M.fixedIntegral L h).one_mem⟩

variable [IsTopologicalRing L]
local instance : IsTopologicalGroup B := affinePointsIsTopologicalGroup G (CommAlgCat.of k L)
local instance : MeasurableSpace F := borel _
local instance : BorelSpace F := ⟨rfl⟩

/-- The left Haar measure giving the chosen model's integral points mass one. -/
def fixedHaar : Measure F := Measure.haarMeasure (M.fixedIntegralCompact L h)

instance fixedHaar_isHaarMeasure : (M.fixedHaar L h).IsHaarMeasure := by
  unfold fixedHaar
  infer_instance

theorem fixedHaar_self : M.fixedHaar L h (M.fixedIntegral L h : Set F) = 1 :=
  Measure.haarMeasure_self (K₀ := M.fixedIntegralCompact L h)

theorem fixedHaar_eq_iff [LocallyOfFiniteType G.X.hom] (dg : Measure F) [dg.IsHaarMeasure] :
    M.fixedHaar L h = dg ↔ dg (M.fixedIntegral L h : Set F) = 1 := by
  let := rationalPoint_secondCountableTopology k G
  have : SecondCountableTopology F := (e).symm.toHomeomorph.isEmbedding.secondCountableTopology
  have := (M.fixedIntegralCompact L h).locallyCompactSpace_of_group
  exact Measure.haarMeasure_eq_iff (M.fixedIntegralCompact L h) dg

end Langlands.GroupScheme.IntegralModel
