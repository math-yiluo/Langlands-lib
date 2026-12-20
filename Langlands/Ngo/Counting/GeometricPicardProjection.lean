import Langlands.Ngo.Counting.NeutralPicard
import Langlands.Ngo.Local.PicardPointsTwists
import Langlands.GroupScheme.IntegralModel.GenericCommutativity

/-! # Coefficient action and neutral projection on geometric twists -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.GroupScheme.FppfTorsor
open Langlands.GroupScheme.GaloisPointComparison Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Counting

open Langlands.Ngo.Local

universe u

section

variable {K F : Type u} [Field K] [Field F] [ValuativeRel F]
  [ValuativeRel (LaurentSeries K)] [Algebra F (LaurentSeries K)] [ValuativeExtension F (LaurentSeries K)]
  {J : CommGroupScheme (Spec (CommRingCat.of F))}
  (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ Spec (CommRingCat.of ↥𝒪[LaurentSeries K]))
  (hb : Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ b =
    Spec.algebraMap ↥𝒪[LaurentSeries K] (LaurentSeries K))
  (M : IntegralModel ↥𝒪[F] F J.toGrp) (hM : M.IsSmooth)

/-- The model on the disc inherits commutativity from its generic fibre. -/
theorem geometricModel_comm : IsCommMonObj (geometricModel b hb M).group.X :=
  IntegralModel.isCommMonObj_group _

include hM in
/-- The geometric disc model is smooth by two changes of base. -/
theorem geometricModel_smooth : Smooth (geometricModel b hb M).group.X.hom := by
  let : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation (LaurentSeries K)) := by
    constructor
    intro x y
    change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
      ValuativeRel.valuation (LaurentSeries K) (algebraMap F (LaurentSeries K) x) ≤
        ValuativeRel.valuation (LaurentSeries K) (algebraMap F (LaurentSeries K) y)
    simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]
  have : Smooth (M.baseChangeValued (LaurentSeries K)).group.X.hom :=
    M.isSmooth_baseChange ↥𝒪[LaurentSeries K] (LaurentSeries K) hM
  exact IntegralModel.smooth_baseChangeModel _ b hb

/-- The group of geometric framed twists for the pulled back model. -/
abbrev geometricTwists (hM : M.IsSmooth) : CommGrpCat.{u+1} :=
  letI := geometricModel_comm b hb M
  letI := geometricModel_smooth b hb M hM
  (Picard.functorOfTwists (k := CommRingCat.of K) twistedTorsorStatement
    (geometricModel b hb M).group).obj (CommAlgCat.of K K)

/-- A generic point gives a twist by its loop on the punctured disc. -/
def geometricTwistClass (hM : M.IsSmooth) :
    rationalPoints (baseChanged F (LaurentSeries K) J.toGrp) →* geometricTwists b hb M hM :=
  letI := geometricModel_comm b hb M
  letI := geometricModel_smooth b hb M hM
  (picardLoop (k := CommRingCat.of K) twistedTorsorStatement (geometricModel b hb M).group
    (CommAlgCat.of K K)).comp (rationalLoopEquiv (geometricModel b hb M)).toMonoidHom

/-- The coefficient action is specified on the twists of generic loops. -/
def ActsOnGeometricTwists (hM : M.IsSmooth) (τ : LaurentSeries K ≃ₐ[F] LaurentSeries K)
    (s : geometricTwists b hb M hM ≃* geometricTwists b hb M hM) : Prop :=
  ∀ x, s (geometricTwistClass b hb M hM x) =
    geometricTwistClass b hb M hM (rationalConjugate F (LaurentSeries K) J.toGrp τ x)

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Extension of the framed torsor along the map to the neutral model. -/
def geometricNeutralProjection (hM : M.IsSmooth) (D : IntegralModel.BoundedTorusModel J)
    [GeometricallyConnected M.group.X.hom] :
    geometricTwists b hb M hM ⟶ geometricTwists b hb D.neutral D.neutral_smooth :=
  letI := geometricModel_comm b hb M
  letI := geometricModel_smooth b hb M hM
  letI := geometricModel_comm b hb D.neutral
  letI := geometricModel_smooth b hb D.neutral D.neutral_smooth
  (picardExtension (k := CommRingCat.of K) twistedTorsorStatement
    (geometricModelMap b hb M D.neutral (toNeutralModel M D hM)).hom).app (CommAlgCat.of K K)

end

set_option maxHeartbeats 1500000 in
/-- The quotient comparison realizes the coefficient action on geometric
twists and identifies the neutral projection with extension of torsors. -/
def GeometricPicardProjectionStatement : Prop :=
  ∀ {K F : Type u} [Field K] [IsAlgClosed K] [Field F] [ValuativeRel F]
    [ValuativeRel (LaurentSeries K)] [Algebra F (LaurentSeries K)] [ValuativeExtension F (LaurentSeries K)]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {J : CommGroupScheme (Spec (CommRingCat.of F))}
    (b : Spec (CommRingCat.of (PowerSeries K)) ⟶ Spec (CommRingCat.of ↥𝒪[LaurentSeries K])) [IsIso b]
    (hb : Spec.algebraMap (PowerSeries K) (LaurentSeries K) ≫ b =
      Spec.algebraMap ↥𝒪[LaurentSeries K] (LaurentSeries K))
    (M : IntegralModel ↥𝒪[F] F J.toGrp) (hM : M.IsSmooth),
    let E := LaurentSeries K
    ∃ e : PicardPoints M E ≃* geometricTwists b hb M hM,
      (∀ x, e (picardClass M E x) = geometricTwistClass b hb M hM x) ∧
      (∀ (τ : E ≃ₐ[F] E)
        (hτ : ∀ z, τ z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[E] E)),
        ∃ s, ActsOnGeometricTwists b hb M hM τ s ∧
          (∀ s', ActsOnGeometricTwists b hb M hM τ s' → s' = s) ∧
          ∀ y, e (picardAut M E τ hτ y) = s (e y)) ∧
      ∀ (D : IntegralModel.BoundedTorusModel J) [GeometricallyConnected M.group.X.hom],
        ∃ r : PicardPoints D.neutral E ≃* geometricTwists b hb D.neutral D.neutral_smooth,
          (∀ x, r (picardClass D.neutral E x) =
            geometricTwistClass b hb D.neutral D.neutral_smooth x) ∧
          Function.Surjective (geometricNeutralProjection b hb M hM D) ∧
          ∀ y, r (neutralProjection M D hM E y) = geometricNeutralProjection b hb M hM D (e y)

end Langlands.Ngo.Counting
