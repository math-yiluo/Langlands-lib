import Langlands.Endoscopy.Tempered.RationalGermStatement
import Langlands.Endoscopy.Tempered.RationalRemovalProof
import Langlands.Endoscopy.Tempered.InducedGermProof
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof
import Langlands.Analysis.Local.ModularCharacterTriviality
import Langlands.Representation.Aubert.General.RationalReductiveUnimodularityProof
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction
import Langlands.Representation.Plancherel.DynamicOppositeCanonicalScalar
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # The rational-point scalar and the stable endoscopic distribution -/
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

open _root_.TopologicalSpace

/-- Transport Haar properties through the group model of the rational Borel. -/
theorem rationalBorelHaar {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H : Type h} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (D : RationalBorel F H) (dH : Measure H)
    [dH.IsHaarMeasure] : SigmaCompactSpace H ∧ dH.Regular ∧ dH.IsMulRightInvariant := by
  have := D.reductive.isAffineHom
  have := D.reductive.smooth
  let : SecondCountableTopology (RationalPoint F D.G.X) := rationalPoint_secondCountableTopology F D.G
  let : SecondCountableTopology H := D.points.symm.toHomeomorph.isEmbedding.secondCountableTopology
  refine ⟨inferInstance, inferInstance, ?_⟩
  apply ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one _ dH
  intro g
  rw [← Aubert.General.modularCharacter_continuousMulEquiv D.points.symm g]
  exact Aubert.General.RationalPointFamily.rationalReductiveUnimodularity F D.G D.reductive
    standardCocharacter (D.points.symm g)

private theorem phaseTransport {G : Type} [Group G] {U V : Subgroup G}
    {χ : U →* ℂˣ} {ξ : V →* ℂˣ} (hU : U = V) (hχ : HEq χ ξ)
    (P : ∀ A : Subgroup G, (A →* ℂˣ) → Prop) (h : P U χ) : P V ξ := by
  subst V
  cases eq_of_heq hχ
  exact h

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
private theorem compareGerms {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {G : Type} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
    {M : Type} [Group M] [TopologicalSpace M]
    (P : Subgroup G) (q : P →* M) (δ : SmoothCharacter ℂ P)
    (U : Subgroup G) (χ : U →* ℂˣ) (Uₘ : Subgroup M) (χₘ : Uₘ →* ℂˣ)
    (cells : InducedWhittaker.Cells P q δ U χ Uₘ χₘ)
    {J : Type j} [Fintype J] (ρ : CharacterFamily.{0,j,v} M J) (W : M ≃* M)
    (smooth : ∀ b, IsSmooth ((ρ.rep b).comp q))
    (one : ∀ b, Nontrivial (functionals Uₘ χₘ (ρ.rep b)) →
      Module.finrank ℂ (functionals Uₘ χₘ (ρ.rep b)) = 1)
    (w : WhittakerDatum F G) {φ : FiniteParameter F} {u : φ.centralizer}
    (X : EndoscopicPacket.{0,h,a,t,z,e} w u) [NonarchimedeanGroup X.H]
    (lower : X.LowerStrong) :
    let R := fixedInduction P q δ ρ W
    ∀ (A : ∀ b, (R b).IntertwiningMap (R b)),
      RemovalResult.{0,v,j,h,a,z,o,p,k,l,t} dg R A U χ →
        ∃ hR : ∀ b, IsAdmissible (R b),
          (∃ f : SchwartzBruhat G, f ≠ 0 ∧ operatorSum dg R hR A f = 1) ∧
          (∀ b, Nonempty (Splitting.{0,v,v,0} (R b))) ∧
          ∀ (L : ∀ b, Splitting.{0,v,v,0} (R b)) {O : Type o} [Fintype O]
            {B : Type p} [Fintype B] (w' : B → WhittakerDatum F X.H)
            (Y : GermTransfer.{0,h,j,a,v,z,o,p,k,l,r,b,m} ψ dg X.ν
              (occurrenceFamily L) X.packet.characters X.matching U χ O
              (fun q => (w' q).U) (fun q => (w' q).χ)),
            fourierTransferFactor ψ Y.A.β Y.B.β * Y.Δ Y.a₀ = 1 ∧
            ∀ c : ℂ, Proportional X.matching (operatorSum dg R hR A)
              (X.packet.characters.weighted X.ν X.stable) c →
              c = 1 ∧ ∀ f f', X.matching f f' →
                X.packet.characters.weighted X.ν X.stable f' = operatorSum dg R hR A f := by
  intro R A result
  obtain ⟨hR, hf, hl, hcomp⟩ := result
  refine ⟨hR, hf, hl, ?_⟩
  intro L O _ B _ w' Y
  obtain ⟨scG, regG, rightG⟩ := rationalBorelHaar w.toRationalBorel dg
  obtain ⟨scH, regH, rightH⟩ := rationalBorelHaar X.w₀.toRationalBorel X.ν
  obtain ⟨norm, E, _, _, _, _, _, _, _, Z, Z', hreal⟩ :=
    inducedGerm ψ dg P q δ U χ Uₘ χₘ cells ρ W smooth one L X.ν X.packet.characters X.matching
      (fun q => (w' q).U) (fun q => (w' q).χ) Y
  exact ⟨norm, (hcomp L).2 X.ν X.packet.characters X.matching
    (fun q => (w' q).U) (fun q => (w' q).χ) (E.test Z Z' hreal)
    (fun q => (X.labels (w' q)).value) X.stable (fun q => X.degree (w' q))
    (fun q => lower (w' q))⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
/-- The operator sum on the fixed inducing classes has scalar one. -/
theorem rationalGerm : RationalGermStatement.{j,y,h,a,z,o,p,k,l,t,v,s,d,e,r,b,m} := by
  intro F _ _ _ _ _ G hG T i hi ν ζ
  have := hG.isAffineHom
  have := hG.smooth
  have := hi.isSplitSubtorus.mono
  have := (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).fintype
  let : TotallyDisconnectedSpace (RationalPoint F G.X) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F G.X
  intro D U hν hζ C ψ hc ha χ Uₘ χₘ _ _ dg _ w wₘ hU hχ hUₘ hχₘ φ φₘ Sₘ _ _ Cₘ Qₘ u W X
    levi lower hunit hm R A hcopy
  have strong := phaseTransport hUₘ hχₘ
    (fun V ξ => SmoothStrong V ξ Qₘ.π Qₘ.pairing.value) levi
  have one := phaseTransport hUₘ hχₘ (fun V ξ => ∀ q, Nontrivial (functionals V ξ (Qₘ.π q)) →
    Module.finrank ℂ (functionals V ξ (Qₘ.π q)) = 1) hm
  have fixes := phaseTransport hU hχ (FixesOneCopy.{0,v,j,y} R A) hcopy
  have : NonarchimedeanGroup X.H := by
    refine ⟨fun V hV => ?_⟩
    obtain ⟨J, -, hJ⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig X.H).mp
      Langlands.Topology.isLocallyProfinite_of_mathlib).2 V hV
    exact ⟨J, hJ⟩
  obtain ⟨n, hn, hn'⟩ := ha
  have cells := (pinnedHeredity F G hG T i hi ν ζ hν hζ C ψ hc).2.2 n hn hn'
  have smooth (q : Qₘ.I) : IsSmooth ((Qₘ.π q).comp D.split.projection) :=
    isSmooth_comp _ (Plancherel.DynamicOppositeCanonicalScalar.projection_continuous
      (CommGroupScheme.groupHom ζ ≫ i)) (Qₘ.adm q).1
  exact compareGerms.{j,h,a,z,o,p,k,l,t,v,e,r,b,m} ψ dg D.P D.split.projection D.half
    U χ Uₘ χₘ cells Qₘ.characters W.levi.toMulEquiv smooth one w X lower A
    (rationalRemoval.{j,y,h,a,z,o,p,k,l,t,0,v,s} F G hG T i hi ν ζ
      hν hζ C ψ hc ⟨n, hn, hn'⟩ dg Qₘ.characters Qₘ.pairing.value W hunit one strong A fixes)

end Langlands.Endoscopy.Tempered
