import Langlands.Ngo.Nonstandard.PairedDiscriminant
import Langlands.Ngo.Nonstandard.TransverseParameters

/-! # The common transverse open of paired Hitchin bases -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v i j y z
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.AlgebraicGeometry.Picard Langlands.AlgebraicGeometry.AlgebraicSpace
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard

namespace Langlands.Ngo.Nonstandard
open Hitchin Hitchin.JetFlat FramedSimple

variable {k A B : Type u} [Field k] [CommRing A] [CommRing B]
    {X : Over (sp k)} {s : sp A ⟶ sp k} {t : sp B ⟶ sp k} {D : LineBundle X.left}

section
variable (U : (sp A).Opens)

/-- Regard a parameter open as a scheme over the ground field. -/
def parameterOpen (s : sp A ⟶ sp k) (U : (sp A).Opens) : Over (sp k) := Over.mk (U.ι ≫ s)

def parameterOpenInclusion (s : sp A ⟶ sp k) (U : (sp A).Opens) : parameterOpen s U ⟶ Over.mk s :=
  Over.homMk U.ι rfl

/-- Restrict the universal parameter, or any family, to the given open. -/
def onParameterOpen {C : Over X.left} (p : Parameter X C (Over.mk s)) :
    Parameter X C (parameterOpen s U) :=
  (Over.pullback X.hom).map (parameterOpenInclusion s U) ≫ p
end

namespace PairedCoefficients
attribute [local instance] group
variable (P : PairedCoefficients.{u,v,i,j,y,z} X)
    (p : Parameter X (P.L.twistedBase D) (Over.mk s))

theorem relative_arc_order {F : Type u} [Field F] {f : sp (PowerSeries F) ⟶ X.left}
    (j : Over.mk f ⟶ family X (Over.mk s)) (r : LineFrame D (Over.mk f)) :
    ((Scheme.ΓSpecIso (.of (PowerSeries F))).hom
      ((relativeDiscriminant P.R (p ≫ (P.coeffIso D).hom)).value j r)).order =
    ((Scheme.ΓSpecIso (.of (PowerSeries F))).hom
      ((relativeDiscriminant P.L p).value j r)).order := by
  obtain ⟨a, ha, he⟩ := P.framed_unit (j ≫ p) r
  have hu : IsUnit ((Scheme.ΓSpecIso (.of (PowerSeries F))).hom a) :=
    ha.map (Scheme.ΓSpecIso (.of (PowerSeries F))).hom.hom
  simp only [relativeDiscriminant, ← Category.assoc]
  rw [he, map_mul, PowerSeries.order_mul, PowerSeries.order_zero_of_isUnit hu, zero_add]

theorem relative_simple_iff {F : Type u} [Field F] (x : sp F ⟶ (family X (Over.mk s)).left) :
    HasArc (relativeDiscriminant P.R (p ≫ (P.coeffIso D).hom)) (projection X _) x ↔
    HasArc (relativeDiscriminant P.L p) (projection X _) x := by
  unfold HasArc equation
  simp only [P.relative_arc_order]

variable [Smooth X.hom]

/-- The two discriminants give the same relative simple locus before projecting. -/
theorem simpleOpen_eq : simpleOpen P.R (p ≫ (P.coeffIso D).hom) = simpleOpen P.L p := by
  ext y
  let Y := (family X (Over.mk s)).left
  let x := Y.fromSpecResidueField y
  have hx : x (IsLocalRing.closedPoint (Y.residueField y)) = y := Scheme.fromSpecResidueField_apply y _
  rw [← hx]
  exact (mem_locus _ (projection X (Over.mk s)) x).trans
    ((P.relative_simple_iff p x).trans (mem_locus _ (projection X (Over.mk s)) x).symm)

variable [IsProper X.hom]

theorem transverseOpen_eq : transverseOpen P.R (p ≫ (P.coeffIso D).hom) = transverseOpen P.L p := by
  unfold transverseOpen
  simp only [P.simpleOpen_eq]

variable (D) (e : (schemeYoneda _).obj (Over.mk s) ≅ base X (P.L.twistedBase D))
  (f : (schemeYoneda _).obj (Over.mk t) ≅ base X (P.R.twistedBase D))

theorem baseIso_transverse : (P.baseIso D e f).hom.left ⁻¹ᵁ transverseOpen P.R (evaluation X f) =
    transverseOpen P.L (evaluation X e) := by
  rw [← transverseOpen_pullback, P.evaluation_baseIso, P.transverseOpen_eq]

/-- Restrict the paired base isomorphism to the open of transverse parameters. -/
def transverseIso : parameterOpen s (transverseOpen P.L (evaluation X e)) ≅
    parameterOpen t (transverseOpen P.R (evaluation X f)) := by
  let U := transverseOpen P.R (evaluation X f)
  let i := P.baseIso D e f
  have : IsIso i.hom.left := inferInstanceAs (IsIso ((Over.forget _).map i.hom))
  let j := asIso (i.hom.left ∣_ U)
  refine Over.isoMk ((sp A).isoOfEq (P.baseIso_transverse D e f).symm ≪≫ j) ?_
  change (((sp A).isoOfEq (P.baseIso_transverse D e f).symm).hom ≫ (i.hom.left ∣_ U)) ≫
    U.ι ≫ (Over.mk t).hom = _
  rw [Category.assoc, morphismRestrict_ι_assoc, i.hom.w]
  exact (sp A).isoOfEq_hom_ι_assoc _ _

theorem transverseIso_inclusion : (P.transverseIso D e f).hom ≫
    parameterOpenInclusion t (transverseOpen P.R (evaluation X f)) =
    parameterOpenInclusion s (transverseOpen P.L (evaluation X e)) ≫ (P.baseIso D e f).hom := by
  let U := transverseOpen P.R (evaluation X f)
  apply Over.OverMorphism.ext
  change (((sp A).isoOfEq (P.baseIso_transverse D e f).symm).hom ≫
     ((P.baseIso D e f).hom.left ∣_ U)) ≫ U.ι = _
  rw [Category.assoc, morphismRestrict_ι]
  exact (sp A).isoOfEq_hom_ι_assoc _ _

/-- The two universal families are still paired after restriction. -/
theorem transverseIso_parameter : (Over.pullback X.hom).map (P.transverseIso D e f).hom ≫
    onParameterOpen (transverseOpen P.R (evaluation X f)) (evaluation X f) =
    onParameterOpen (transverseOpen P.L (evaluation X e)) (evaluation X e) ≫ (P.coeffIso D).hom := by
  rw [onParameterOpen, onParameterOpen, ← Category.assoc, ← Functor.map_comp,
    P.transverseIso_inclusion, Functor.map_comp, Category.assoc, P.evaluation_baseIso, Category.assoc]

end PairedCoefficients
end Langlands.Ngo.Nonstandard
