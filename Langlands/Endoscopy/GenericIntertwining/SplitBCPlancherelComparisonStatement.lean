import Langlands.Endoscopy.GenericIntertwining.SplitBCNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.ClassicalLeviParameter
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockPairs
import Langlands.Endoscopy.GenericIntertwining.ClassicalStandardLift
import Langlands.Endoscopy.GenericIntertwining.ClassicalTemperedPackets
import Langlands.Endoscopy.GLNormalization
import Langlands.Endoscopy.GenericIntertwining.SplitBCTemperedInduction
import Langlands.Global.SplitBCGenericGlobalizationBelow
import Langlands.Global.SplitBCLocalGlobalCompatibility

/-! # The tempered Plancherel comparison for split symplectic and odd orthogonal groups -/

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

/-- Arthur's meromorphic return identity for every pair of parabolics with the given
standard Levi. The residual packet, its induction data and the localization of its
globalization use one system of identifications. The classification hypotheses are
restricted to standard degree strictly below that of the ambient group. -/
def SplitBCPlancherelComparisonStatement : Prop :=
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
    SameLeviFamily.PlancherelOn
        (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c).M)
        (unramifiedTwist π (splitBCBlockValuation F b c)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) J
        (fun s => normalizingFactor (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c).M C
          (frameWeightData (BC.frame F b n) (BC.level b c) wt pair cont) s)

end Langlands.Endoscopy.GenericIntertwining
