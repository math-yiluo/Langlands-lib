import Langlands.Endoscopy.GenericIntertwining.SplitBCNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.ClassicalLeviParameter
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs
import Langlands.Endoscopy.GenericIntertwining.ClassicalStandardLift
import Langlands.Endoscopy.GenericIntertwining.ClassicalTemperedPackets
import Langlands.Endoscopy.GLNormalization
import Langlands.Endoscopy.GenericIntertwining.SplitBCTemperedInduction
import Langlands.Global.SplitBCGenericGlobalizationBelow
import Langlands.Global.SplitBCLocalGlobalCompatibility

import Langlands.Endoscopy.GenericIntertwining.PadicProductLaws

/-! # Arthur's normalized operators at imaginary parameters for split Sp and odd SO -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Aubert.General
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open _root_.Langlands.Endoscopy.Classification _root_.Langlands.Endoscopy.Parameter
open Langlands.Correspondence Langlands.Weil.Local
open Langlands.Global.ClassicalMatrixModel
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.SplitBC.PadicPoints

universe u v uP uA vL wL i g r o a y z

/-- On the imaginary axis the selected family is a holomorphic value of `r⁻¹ J` on
`P(M)`, has identity diagonal, and is multiplicative for every triple in `P(M)`. -/
def SplitBCNormalizedAxisStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (b : SplitBC.Family) (n : ℕ)
    (c : EvenOrthogonal.Cuts n)
    (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier)
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    (C : Conventions.{u,v} F (baseExtension F))
    (cGL : FullMap.{u,uP,uA} F)
    (L : LocalSystem.{u,vL,wL,i,g,r,o,a} (localWeilGroup F))
    (eL : PacketPointIdentifications F b L)
    (ψL : (b.index (n - c.last) : Classification.Index (Quadratic (localWeilGroup F))).Param)
    (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d)
    (pair : Weight n → Pair.{u,v} F (baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (ϖ : F.Carrierˣ)
    (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c)).length → ClassicalTits.Lattice n)
    (K : Subgroup (SplitBC.points b n F.Carrier))
    {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (SplitBC.standardParabolic (b := b) F c).M V)
    {W : c.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) F.Carrier) (W k))
    {U : Type z} [AddCommGroup U] [Module ℂ U]
    (σ : Representation ℂ (SplitBC.points b (n - c.last) F.Carrier) U)
    (J : ∀ s, SameLeviFamily (SplitBC.standardParabolic (b := b) F c).M
      (unramifiedTwist π (splitBCBlockValuation F b c)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s)),
    IsFullCorrespondence F cGL →
    IsBaseCharacter F ψ C.ψ →
    TemperedStandardLiftBelow F ψ.complex (GLNormalization.artinMap F cGL) L
      (b.index n : Classification.Index (Quadratic (localWeilGroup F))).degree →
    ComponentTemperedPacketsBelow L
      (b.index n : Classification.Index (Quadratic (localWeilGroup F))).degree →
    SplitBC.TemperedInductionBelow.{u,uP,uA,vL,wL,i,g,r,o,a,z}
      F b (GLNormalization.artinMap F cGL) L eL
      (b.index n : Classification.Index (Quadratic (localWeilGroup F))).degree →
    SplitBCGenericGlobalizationBelow.{u,z} F b
      (b.index n : Classification.Index (Quadratic (localWeilGroup F))).degree →
    IsLocalGlobalCompatible.{u,uP,uA,vL,wL,i,g,r,o,a,z}
      F b (GLNormalization.artinMap F cGL) L eL
      (b.index n : Classification.Index (Quadratic (localWeilGroup F))).degree →
    SplitBC.IsTemperedLeviParameter F b c (GLNormalization.artinMap F cGL) L ψL
      (eL (n - c.last) ψL) X π τ σ →
    BlockPairs (BC.level b c) X pair →
    (PadicField.canonicalTopologicalData F).ord (ϖ : F.Carrier) = 1 →
    ExponentsMatch (BC.frame F b n) (BC.level b c) (splitBCBlockValuation F b c)
      ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)
      ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) ϖ wt →
    IsCompact (K : Set (SplitBC.points b n F.Carrier)) →
    IsOpen (K : Set (SplitBC.points b n F.Carrier)) →
    (∀ Q ∈ parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c).M,
      ∀ g : SplitBC.points b n F.Carrier, ∃ q ∈ Q.P, ∃ k ∈ K, g = q * k) →
    letI : ∀ Q Q' : LeviParabolic (SplitBC.standardParabolic (b := b) F c).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c).M)
        (unramifiedTwist π (splitBCBlockValuation F b c)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) J →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c).M)
        (unramifiedTwist π (splitBCBlockValuation F b c)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ))
        (splitBCArthurMeasure F b n μF) J →
    let std := fun d => SplitBC.standardParabolic (b := b) F d
    let M := (std c).M
    let S := parabolicsWithLevi std M
    let πs := unramifiedTwist π (splitBCBlockValuation F b c)
      ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)
    let r := normalizingFactor std M C
      (frameWeightData (BC.frame F b n) (BC.level b c) wt pair cont)
    (∀ s₀ : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c)).length → ℂ,
      (∀ j, (s₀ j).re = 0) →
      SameLeviFamily.IsNormalizedValue K S πs J r s₀
        (SameLeviFamily.normalizedValue K S πs J r s₀)) ∧
    SameLeviFamily.SourceAxisLaws K S πs J r

end Langlands.Endoscopy.GenericIntertwining
