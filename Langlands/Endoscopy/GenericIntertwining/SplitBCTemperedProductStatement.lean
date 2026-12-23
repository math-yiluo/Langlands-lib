import Langlands.Endoscopy.GenericIntertwining.ClassicalProductStatement
import Langlands.Endoscopy.GenericIntertwining.SplitBCBlockParameter
import Langlands.Endoscopy.GenericIntertwining.SplitBCNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversions
import Langlands.Endoscopy.GenericIntertwining.PadicBaseFrame

/-! # Products of Arthur's normalized Weyl operators on `Sp_{2n}`, `SO_{2n+1}` for tempered representations

Proposition 1.7.2 of AGIKMS v3 on the matrix model `SplitBC.points b n F` of `Sp_{2n}` or
`SO_{2n+1}` over a p-adic field `F`, for an irreducible representation `π` of a standard Levi
subgroup whose unramified twist `π_{s₀}` has a tempered Levi parameter
(`SplitBC.IsTemperedLeviParameter`), with the L-normalization given by the Weil–Deligne pairs
of that parameter. The same-Levi parts are the
values at `s₀` of Arthur's normalized family `r_{Q'|Q}(s)⁻¹ J_{Q'|Q}(π_s)`; their
multiplicativity on the parabolic decompositions of the Levi subgroup is a hypothesis. The
scalars are those of any split parameter datum whose pairs are the block pairs of the Levi
parameter of `π_{s₀}`.
-/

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

/-- Proposition 1.7.2 of AGIKMS v3 on `Sp_{2n}` and `SO_{2n+1}` at an unramified twist `π_{s₀}`
with a tempered Levi parameter, for Tits lifts with a Tits correction and Arthur's normalized
same-Levi operators at `s₀`, assuming their multiplicativity on `P(M)`; the scalars are those of
the block pairs of the Levi parameter of `π_{s₀}`. -/
def SplitBCTemperedProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : AdditiveCharacter F (baseExtension F))
    (C : PadicClassical.Constants.{u,v} F (baseExtension F) ψ)
    {ψF : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψF)
    (N : Conventions.{u,v} F (baseExtension F))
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
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z)))
    (s₀ : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c₁)).length → ℂ),
    IsCompact (K : Set (SplitBC.points b n F.Carrier)) →
    IsOpen (K : Set (SplitBC.points b n F.Carrier)) → r.rep ∈ K →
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
      (unramifiedTwist π (splitBCBlockValuation F b c₁)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) τ σ →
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
        (splitBCArthurMeasure F b n μF) Jπ →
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
        (splitBCArthurMeasure F b n μF) Jπ' →
    let Rπ := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c₁).M)
      (unramifiedTwist π (splitBCBlockValuation F b c₁)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) Jπ
      (fun z => normalizingFactor (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c₁).M N
        (frameWeightData (BC.frame F b n) (BC.level b c₁) wt pair cont) z) s₀
    let Rπ' := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c₂).M)
      (fun z => r.act (unramifiedTwist π (splitBCBlockValuation F b c₁)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z)) Jπ'
      (fun z => normalizingFactor (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c₂).M N
        (frameWeightData (BC.frame F b n) (BC.level b c₂) (fun i => w.act (wt i))
          (fun β => pair ((weightTransport w).symm β))
          (fun β => cont ((weightTransport w).symm β))) z) s₀
    Rπ.MultiplicativeOn
        (parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
          (SplitBC.standardParabolic (b := b) F c₁).M) →
  ∀ J : PadicClassical.Parameter.{u,v} ψ C.w (BC.level b c₁) P,
    BlockPairs (BC.level b c₁) X J.pair → J.splitting = .split →
    let B := J.factors R C.e C.ε C.system C.μ C.Φ
    t.normalizedOperator
        (unramifiedTwist π (splitBCBlockValuation F b c₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) Rπ B.direct =
      ((SplitBC.standardParabolic (b := b) F c₃).map
          (q.p.cast (unramifiedTwist π (splitBCBlockValuation F b c₁)
            ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀))).comp
        ((s.normalizedOperator (r.act (unramifiedTwist π (splitBCBlockValuation F b c₁)
            ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀)) Rπ' B.second).comp
          (r.normalizedOperator (unramifiedTwist π (splitBCBlockValuation F b c₁)
            ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) Rπ B.first))

end Langlands.Endoscopy.GenericIntertwining
