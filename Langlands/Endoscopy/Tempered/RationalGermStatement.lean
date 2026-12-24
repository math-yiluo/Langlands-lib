import Langlands.Endoscopy.Tempered.RationalRemovalStatement
import Langlands.Endoscopy.Tempered.InducedGermStatement
import Langlands.Endoscopy.Generic.Induction
import Langlands.Topology.LocallyProfiniteProof

/-! # Generic normalization on rational points from matching orbital germs -/
noncomputable section
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.Tempered
open _root_.MeasureTheory HarmonicAnalysis Whittaker Induction Generic
open GenericIntertwining GenericIntertwining.RationalWeyl
open Plancherel.DynamicOppositeStandardIntertwining RationalHeredity

universe j y h a z o p k l t v s d e r b m

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

set_option maxHeartbeats 2800000 in
set_option maxRecDepth 4096 in
/-- Comparison for the fixed-class sum and the stable endoscopic packet.
The compatible coordinates and the orbital transfer data are explicit. -/
def RationalGermStatement : Prop :=
  ∀ (F : Type) [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    (hG : IsConnectedReductive G) (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) (hi : IsMaximalSplitTorus i) (ν ζ : cocharacterLattice T),
    haveI := hG.isAffineHom
    haveI := hG.smooth
    haveI := hi.isSplitSubtorus.mono
    haveI := (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).fintype
    letI : TotallyDisconnectedSpace (RationalPoint F G.X) :=
      rationalPoint_totallyDisconnectedSpace_of_localField F G.X
    let D := datum (CommGroupScheme.groupHom ζ ≫ i)
    let U := radical (CommGroupScheme.groupHom ν ≫ i)
    IsGenericCocharacter i ν → Dominant i ν ζ →
    ∀ (C : SimpleCoordinates i ν) (ψ : UnitaryAdditiveCharacter F),
    (∀ a, Continuous (C.entry a)) →
    (∃ w : normalizerPoints i, Aligned i ν ζ w ∧ C.Compatible ζ w) →
    let χ := C.phase ψ
    let Uₘ := standardPart i ν ζ
    let χₘ := χ.comp (standardInclusion i ν ζ)
    ∀ [MeasurableSpace (RationalPoint F G.X)] [BorelSpace (RationalPoint F G.X)]
      (dg : Measure (RationalPoint F G.X)) [dg.IsHaarMeasure]
      (w : WhittakerDatum F (RationalPoint F G.X)) (wₘ : WhittakerDatum F D.M),
      w.U = U → HEq w.χ χ → wₘ.U = Uₘ → HEq wₘ.χ χₘ →
    ∀ {φ φₘ : FiniteParameter F} {Sₘ : Type s} [Group Sₘ] [Fintype Sₘ]
      {Cₘ : φₘ.Components Sₘ} (Qₘ : SmoothPacket.{0,0,j,s,v,d} wₘ Cₘ)
      (u : φ.centralizer) (W : Lift D D) (X : EndoscopicPacket.{0,h,a,t,z,e} w u),
      SmoothConjecture wₘ Qₘ → X.LowerStrong →
      (∀ b, IsUnitarizable (Qₘ.π b)) →
      (∀ b, Nontrivial (functionals wₘ.U wₘ.χ (Qₘ.π b)) →
        Module.finrank ℂ (functionals wₘ.U wₘ.χ (Qₘ.π b)) = 1) →
      let R := fixedInduction D.P D.split.projection D.half Qₘ.characters W.levi.toMulEquiv
      ∀ A : ∀ b, (R b).IntertwiningMap (R b),
        FixesOneCopy.{0,v,j,y} R A w.U w.χ →
        ∃ hR : ∀ b, IsAdmissible (R b),
          (∃ f : SchwartzBruhat (RationalPoint F G.X), f ≠ 0 ∧ operatorSum dg R hR A f = 1) ∧
          (∀ b, Nonempty (Splitting.{0,v,v,0} (R b))) ∧
          letI : NonarchimedeanGroup X.H := by
            refine ⟨fun V hV => ?_⟩
            obtain ⟨J, -, hJ⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig X.H).mp
              Langlands.Topology.isLocallyProfinite_of_mathlib).2 V hV
            exact ⟨J, hJ⟩
          ∀ (L : ∀ b, Splitting.{0,v,v,0} (R b)) {O : Type o} [Fintype O]
            {B : Type p} [Fintype B] (w' : B → WhittakerDatum F X.H)
            (Y : GermTransfer.{0,h,j,a,v,z,o,p,k,l,r,b,m} ψ dg X.ν
              (occurrenceFamily L) X.packet.characters X.matching U χ O
              (fun q => (w' q).U) (fun q => (w' q).χ)),
            fourierTransferFactor ψ Y.A.β Y.B.β * Y.Δ Y.a₀ = 1 ∧
            ∀ c : ℂ, Proportional X.matching (operatorSum dg R hR A)
              (X.packet.characters.weighted X.ν X.stable) c →
              c = 1 ∧ ∀ f f', X.matching f f' →
                X.packet.characters.weighted X.ν X.stable f' = operatorSum dg R hR A f

end Langlands.Endoscopy.Tempered
