import Langlands.Endoscopy.CoTempered.ArthurRationalLevels
import Langlands.GroupScheme.Rational.RootSubgroupLieImage
import Langlands.GroupScheme.Reductive.SteinbergBigCellGeometry

/-! # Inversion dimensions at a rational parabolic cut -/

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

open Langlands.GroupScheme.Dynamic (unipotent oppositeCocharacter)

/-- For a moving factor compare the inversion groups under its scheme
inclusion. For the outer lift the inversion group is the outer radical. -/
def ArthurRationalOrbitsStatement : Prop :=
  ∀ {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [MeasurableSpace k] [BorelSpace k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}
    (T : CompactModel i) (w : Lift (datum χ) (datum χ)) (μ₀ : AdditiveHaarMeasure k)
    (C : ArthurSection (datum χ) w.pullback),
    RationalLevel T w μ₀ C → Dynamic.IsCompatibleNestedPair χ ψ → OnTorus i ψ →
    (∀ {H : GroupScheme (Spec (CommRingCat.of k))}
      [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
      {S' : CommGroupScheme (Spec (CommRingCat.of k))} {i' : S'.toGrp ⟶ H}
      {τ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ H}
      (T' : CompactModel i') (v : Lift (datum τ) (datum τ))
      (B : ArthurSection (datum τ) v.pullback) (j : H ⟶ G) [Mono j.hom.hom]
      {W : Type u} [Group W] [TopologicalSpace W]
      (θ : levi ψ ≃ₜ* W × RationalPoint k H.X),
      RationalLevel T' v μ₀ B →
      (∀ y : RationalPoint k H.X, (θ.symm (1,y)).val = y ≫ j.hom.hom) →
      (∀ y : (datum τ).N, y.val ≫ j.hom.hom ∈ T.K ↔ y.val ∈ T'.K) →
      Dynamic.parabolic (oppositeCocharacter (moved χ w.rep)) ≤
        Dynamic.parabolic (oppositeCocharacter ψ) →
      Dynamic.centralizer ψ ⊓ unipotent χ = (unipotent τ).map j →
      (unipotent (oppositeCocharacter (moved χ w.rep))).comap j =
        unipotent (oppositeCocharacter (moved τ v.rep)) →
      inversionDimension w = inversionDimension v ∧
        (refinedLevi (outer T.level.reductive ψ) θ).Tests C B) ∧
    ∀ (a : Lift (datum ψ) (datum ψ)) (B : ArthurSection (datum ψ) a.pullback)
      (p : (datum χ).P), RationalLevel T a μ₀ B → w.rep⁻¹ = p.val * a.rep⁻¹ →
      moved ψ a.rep = oppositeCocharacter ψ →
      Dynamic.IsCompatibleNestedPair (oppositeCocharacter (moved χ w.rep)) ψ →
      Dynamic.centralizer ψ ⊓ unipotent χ ≤ unipotent (moved χ w.rep) →
      inversionDimension w = inversionDimension a ∧
        ∃ rad : (datum ψ).N ≤ (datum χ).N,
          C.OrbitData B (MonoidHom.id _) (fun n => rad n.property)

end Langlands.Endoscopy.CoTempered
