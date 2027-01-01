import Langlands.Endoscopy.CoTempered.ArthurRefinementOrbits
import Langlands.Endoscopy.GenericIntertwining.LeviMass
import Langlands.Endoscopy.GenericIntertwining.RationalRefinement

/-! # Compact orbit scales for rational Arthur lines -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel ENNReal
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme
namespace Langlands.Endoscopy.CoTempered
open GenericIntertwining GenericIntertwining.RationalWeyl QuotientIntegration
open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition
open Plancherel.StandardIntertwining.CommonLeviSplitting HarmonicAnalysis

universe u
set_option maxHeartbeats 3400000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  pointCountable pointMeasurable pointBorel quotientFieldCountable

section
variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

/-- The normalization in the original same-Levi coordinates. -/
def LeviLevelMass (T : CompactModel i) (w : Lift (datum χ) (datum χ))
    (μ₀ : AdditiveHaarMeasure k) [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
    (ν : Measure (WeylQuotient (datum χ).N w.pullback.N 1)) : Prop :=
  (∀ n : w.pullback.N, MeasurePreserving (rightTranslate w.leviKernel n) ν ν) ∧
    ν (w.leviPatch T.K.toSubgroup) = μ₀.measure (𝒪[k] : Set k) ^ inversionDimension w

/-- Match the chosen section with a special compact and the same-Levi level normalization. -/
def RationalLevel (T : CompactModel i) (w : Lift (datum χ) (datum χ))
    (μ₀ : AdditiveHaarMeasure k) (C : ArthurSection (datum χ) w.pullback) : Prop :=
  letI := C.measurable
  BorelSpace (WeylQuotient (datum χ).N w.pullback.N 1) ∧ C.K = T.K.toSubgroup ∧
    w.rep ∈ T.K ∧ LeviLevelMass T w μ₀ C.μ
end

/-- Existence and uniqueness by counted integral coordinates. For the fixed
lines the normalization gives all the scale and compact projection tests. -/
def ArthurRationalLevelsStatement : Prop :=
  ∀ {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
    (T : CompactModel i) (w : Lift (datum χ) (datum χ)) (μ₀ : AdditiveHaarMeasure k),
    (∀ (_ : T.IntegralLift), OnTorus i (moved χ w.rep) → OnTorus i χ → w.rep ∈ T.K →
      ∀ [MeasurableSpace (WeylQuotient (datum χ).N w.pullback.N 1)]
        [BorelSpace (WeylQuotient (datum χ).N w.pullback.N 1)],
      ∃! ν, LeviLevelMass T w μ₀ ν) ∧
    ∀ (C : ArthurSection (datum χ) w.pullback), RationalLevel T w μ₀ C →
      Jacquet.Localization.IsLimitOfCompactSubgroups (datum χ).N ∧
      (∀ {ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}, OnTorus i ψ →
        ∀ x : parabolic ψ, x.val ∈ C.K → ((outer T.level.reductive ψ).split.projection x).val ∈ C.K) ∧
      C.Calibrated C.radicalLevel (μ₀.measure (𝒪[k] : Set k) ^ inversionDimension w) ∧
      ∀ {G' : GroupScheme (Spec (CommRingCat.of k))}
        [IsAffineHom G'.X.hom] [LocallyOfFiniteType G'.X.hom]
        {S' : CommGroupScheme (Spec (CommRingCat.of k))} {i' : S'.toGrp ⟶ G'}
        {χ' : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G'}
        (T' : CompactModel i') (v : Lift (datum χ') (datum χ'))
        (B : ArthurSection (datum χ') v.pullback), RationalLevel T' v μ₀ B →
        (inversionDimension w = inversionDimension v ∨ μ₀.measure (𝒪[k] : Set k) = 1) →
        C.SameLevelMass B

end Langlands.Endoscopy.CoTempered
