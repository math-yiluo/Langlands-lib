import Langlands.Endoscopy.GenericIntertwining.PadicProductLaws
import Langlands.Endoscopy.GenericIntertwining.SplitBCTemperedProductStatement

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open _root_.Langlands.Endoscopy.LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.CommonClosureWeilDeligne LocalFactor.NonabelianSystem VirtualRepresentation
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned PadicLift
open Weil.Local Parameter
open _root_.Langlands.Endoscopy.Classification
open ClassicalMatrix CentralBlocks MatrixWeight OppositeRoot
open ArthurNormalization Aubert.General Correspondence WeilDeligneRepresentation.LinearAlgebra
open EvenOrthogonal (Cuts StandardFlag)
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints

universe u v y uP uA vL wL i g r o a z

/-- The product of shifted normalized Weyl operators on imaginary parameters
and on a common dense open set, assuming the source same-Levi laws. -/
def SplitBCMeromorphicProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : AdditiveCharacter F (baseExtension F))
    (C : PadicClassical.Constants.{u,v} F (baseExtension F) ψ)
    (b : SplitBC.Family) (n : ℕ) (c₁ c₂ c₃ : Cuts n)
    (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c₁)).length → ClassicalTits.Lattice n)
    (pair : Weight n → Pair.{u,v} F (baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (K : Subgroup (SplitBC.points b n F.Carrier)),
    letI := PadicClassical.baseAlgebra F F.Carrier
    Form (BC.level b c₁) →
  ∀ (w w' : Signed n), (BC.level b c₁).Relative (BC.level b c₂) w →
  ∀ (P : Path (Weight n)) (x : (BC.level b c₁).splitCenter)
    (c : Weight n → (BC.level b c₁).splitCenter) (A R : Path (Lattice n)),
    ClassicalWeight.Realizes (BC.level b c₁) (BC.level b c₂) (BC.level b c₃) w w' P x c →
    ClassicalFold.Realizes (BC.level b c₁) (BC.level b c₂) (BC.level b c₃) w w' A R →
  ∀ (h : (BC.frame F b n).Realizes (BC.level b c₁) (SplitBC.standardParabolic (b := b) F c₁)
      (baseExtension F).field)
    {r : Lift (SplitBC.standardParabolic (b := b) F c₁) (SplitBC.standardParabolic (b := b) F c₂)}
    {s : Lift (SplitBC.standardParabolic (b := b) F c₂) (SplitBC.standardParabolic (b := b) F c₃)}
    {t : Lift (SplitBC.standardParabolic (b := b) F c₁) (SplitBC.standardParabolic (b := b) F c₃)}
    (q : Correction h w w' r s t),
    (BC.frame F b n).read r.rep = ClassicalTits.matrix (BC.kind b) F.Carrier w →
  ∀ {V : Type y} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (π : Representation ℂ (SplitBC.standardParabolic (b := b) F c₁).M V)
    (Jπ : ∀ z, SameLeviFamily (SplitBC.standardParabolic (b := b) F c₁).M
      (unramifiedTwist π (splitBCBlockValuation F b c₁)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z))
    (Jπ' : ∀ z, SameLeviFamily (SplitBC.standardParabolic (b := b) F c₂).M
      (r.act (unramifiedTwist π (splitBCBlockValuation F b c₁)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z))),
    IsCompact (K : Set (SplitBC.points b n F.Carrier)) →
    IsOpen (K : Set (SplitBC.points b n F.Carrier)) → r.rep ∈ K → s.rep ∈ K → t.rep ∈ K →
    ChamberDistance (parabolicsWithLevi (fun e => SplitBC.standardParabolic (b := b) F e) (SplitBC.standardParabolic (b := b) F c₁).M)
      (chamberDistance (fun e => SplitBC.standardParabolic (b := b) F e) (SplitBC.standardParabolic (b := b) F c₁).M) →
    (∀ Q ∈ parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c₁).M,
      ∀ g : SplitBC.points b n F.Carrier, ∃ q ∈ Q.P, ∃ k ∈ K, g = q * k) →
    Langlands.IsAdmissible π → π.IsIrreducible →
  ∀ (cGL : FullMap.{u,uP,uA} F), IsFullCorrespondence F cGL →
  ∀ (Λ : LocalSystem.{u,vL,wL,i,g,r,o,a} (localWeilGroup F))
    (ψL : (b.index (n - c₁.last) : Classification.Index (Quadratic (localWeilGroup F))).Param)
    (e : ((Λ.table (b.index (n - c₁.last)).extension).group
      ((b.index (n - c₁.last)).key ψL)).X ≃ₜ* SplitBC.points b (n - c₁.last) F.Carrier)
    (X : Weight n → Σ d : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) d)
    {W : c₁.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c₁.ends, Representation ℂ (GL (Fin (c₁.width k)) F.Carrier) (W k))
    {Uσ : Type z} [AddCommGroup Uσ] [Module ℂ Uσ]
    (σ : Representation ℂ (SplitBC.points b (n - c₁.last) F.Carrier) Uσ),
    SplitBC.IsTemperedLeviParameter F b c₁ (GLNormalization.artinMap F cGL) Λ ψL e X
      π τ σ →
    letI : ∀ Q Q' : LeviParabolic (SplitBC.standardParabolic (b := b) F c₁).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    letI : ∀ Q Q' : LeviParabolic (SplitBC.standardParabolic (b := b) F c₂).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c₁).M)
        (unramifiedTwist π (splitBCBlockValuation F b c₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) Jπ →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c₁).M)
        (unramifiedTwist π (splitBCBlockValuation F b c₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ))
        (splitBCArthurMeasure F b n C.groundMeasure) Jπ →
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c₂).M)
        (fun z => r.act (unramifiedTwist π (splitBCBlockValuation F b c₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z)) Jπ' →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c₂).M)
        (fun z => r.act (unramifiedTwist π (splitBCBlockValuation F b c₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z))
        (splitBCArthurMeasure F b n C.groundMeasure) Jπ' →
    let S₀ := (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c₁).M)
    let T₀ := (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c₂).M)
    let σ₀ := (unramifiedTwist π (splitBCBlockValuation F b c₁)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ))
    let ϱ₀ := normalizingFactor (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c₁).M C.conventions
        (frameWeightData (BC.frame F b n) (BC.level b c₁) wt pair cont)
    let ϱ₁ := normalizingFactor (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c₂).M C.conventions
        (frameWeightData (BC.frame F b n) (BC.level b c₂) (fun i => w.act (wt i))
          (fun β => pair ((weightTransport w).symm β))
          (fun β => cont ((weightTransport w).symm β)))
    SameLeviFamily.SourceAxisLaws K S₀ σ₀ Jπ ϱ₀ →
    BlockPairs (BC.level b c₁) X pair →
    LiftProduct.IsMeromorphicProduct q.p K S₀ T₀ σ₀ Jπ Jπ' ϱ₀ ϱ₁
      (fun z => (PadicClassical.arrowAt C (BC.level b c₁) (BC.level b c₂) .split pair cont w wt z : ℂ))
      (fun z => (PadicClassical.arrowAt C (BC.level b c₂) (BC.level b c₃) .split
              (fun β => pair ((weightTransport w).symm β)) (fun β => cont ((weightTransport w).symm β)) w' (fun i => w.act (wt i)) z : ℂ))
      (fun z => (PadicClassical.arrowAt C (BC.level b c₁) (BC.level b c₃) .split pair cont (w'.comp w) wt z : ℂ))

end Langlands.Endoscopy.GenericIntertwining
