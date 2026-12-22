import Langlands.Endoscopy.GenericIntertwining.ClassicalModelInverseStatement
import Langlands.Endoscopy.GenericIntertwining.SplitBCNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversions
import Langlands.Endoscopy.GenericIntertwining.PadicBaseFrame

/-! # Inverses of Arthur's normalized Weyl operators on `Sp_{2n}`, `SO_{2n+1}`

The inverse specialization of Proposition 1.7.2 of AGIKMS v3 on the matrix model
`SplitBC.points b n F` of `Sp_{2n}` or `SO_{2n+1}` over a p-adic field `F`: for Weyl elements
`w` and `w'` with `w' ∘ w = 1`, the normalized operator of `w'` after that of `w` is the
identity, when the same-Levi part is the value at `s₀` of Arthur's normalized family. The
multiplicativity of that value on the parabolic decompositions of the Levi subgroup and
`R_{Q|Q} = 1` are hypotheses; the conjugation relation is the one stated in
`SplitBCNormalizedConjugationStatement`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open _root_.Langlands.Endoscopy.LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.CommonClosureWeilDeligne LocalFactor.NonabelianSystem VirtualRepresentation
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned PadicLift
open ClassicalMatrix CentralBlocks MatrixWeight OppositeRoot
open ArthurNormalization Aubert.General Correspondence WeilDeligneRepresentation.LinearAlgebra
open EvenOrthogonal (Cuts StandardFlag)
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.SplitBC.PadicPoints

universe u v a y

/-- The inverse specialization of Proposition 1.7.2 of AGIKMS v3 on `Sp_{2n}` and `SO_{2n+1}`
for Arthur's normalized same-Levi operators at a parameter `s₀`, assuming their
multiplicativity on `P(M)` and `R_{Q|Q} = 1`. -/
def SplitBCArthurInverseStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : AdditiveCharacter F (baseExtension F))
    (C : PadicClassical.Constants.{u,v} F (baseExtension F) ψ)
    {ψF : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψF)
    (N : Conventions.{u,v} F (baseExtension F))
    (b : SplitBC.Family) (n : ℕ) (c₁ c₂ : Cuts n)
    (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c₁)).length → ClassicalTits.Lattice n)
    (pair : Weight n → Pair.{u,v} F (baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (K : Subgroup (SplitBC.points b n F.Carrier)),
    letI := PadicClassical.baseAlgebra F F.Carrier
    Form (BC.level b c₁) →
  ∀ (w w' : Signed n), (BC.frame F b n).Allows w → (BC.frame F b n).Allows w' →
    (BC.level b c₁).Relative (BC.level b c₂) w → (BC.level b c₂).Relative (BC.level b c₁) w' →
    w'.comp w = ⟨Equiv.refl (Fin n), fun _ => false⟩ →
  ∀ (P : Path (Weight n)) (x : (BC.level b c₁).splitCenter)
    (c : Weight n → (BC.level b c₁).splitCenter) (A R : Path (Lattice n)),
    ClassicalWeight.Realizes (BC.level b c₁) (BC.level b c₂) (BC.level b c₁) w w' P x c →
    ClassicalFold.Realizes (BC.level b c₁) (BC.level b c₂) (BC.level b c₁) w w' A R →
  ∀ (S : PadicClassical.Splitting F (baseExtension F) ψ),
    (S = .split → ∀ α, (BC.level b c₁).galois.act α = α) →
  ∀ {m : ℕ} (φ : Pair.{u,v} F (baseExtension F)), φ.toFiniteRepresentation.IsContinuous →
  ∀ (ρ : φ →ₗ[ℂ] Mat m) (ξ : Fin m → Lattice n) (τ : Lattice n →+ Additive ℂˣ)
    (Mo : Model (BC.level b c₁) P C.w S.sign ρ ξ τ)
    (hs : ∀ β, IsStable φ (fibre (BC.level b c₁) ρ ξ β))
    (J : PadicClassical.Parameter.{u,v} ψ C.w (BC.level b c₁) P),
    J.pair = (fun β => subpair (fibre (BC.level b c₁) ρ ξ β) (hs β)) → J.pinned = Mo.diagram.pin →
    J.splitting = S → J.torus = τ →
  ∀ (r : Lift (SplitBC.standardParabolic (b := b) F c₁) (SplitBC.standardParabolic (b := b) F c₂))
    (s : Lift (SplitBC.standardParabolic (b := b) F c₂) (SplitBC.standardParabolic (b := b) F c₁))
    (t : Lift (SplitBC.standardParabolic (b := b) F c₁) (SplitBC.standardParabolic (b := b) F c₁)),
    (BC.frame F b n).Pinned (BC.level b c₁) (BC.level b c₂)
      (SplitBC.standardParabolic (b := b) F c₁) (SplitBC.standardParabolic (b := b) F c₂) w r.rep →
    (BC.frame F b n).Pinned (BC.level b c₂) (BC.level b c₁)
      (SplitBC.standardParabolic (b := b) F c₂) (SplitBC.standardParabolic (b := b) F c₁) w' s.rep →
    t.rep = 1 →
    LiftProduct r s t →
  ∀ {V : Type y} [AddCommGroup V] [Module ℂ V]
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
    GLBlocks.Occurs.{u,v,a,u,u,u,y} p (BC.level b c₁) (baseExtension F).field (BC.frame F b n)
      (SplitBC.standardParabolic (b := b) F c₁) τ
      (unramifiedTwist π (splitBCBlockValuation F b c₁)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) →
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
    (∀ Q ∈ parabolicsWithLevi (fun d => SplitBC.standardParabolic (b := b) F d)
        (SplitBC.standardParabolic (b := b) F c₁).M,
      ∀ f : Q.toParabolic.sections (unramifiedTwist π (splitBCBlockValuation F b c₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀), Rπ Q Q f = f) →
    let B := J.factors R C.e C.ε C.system C.μ C.Φ
    ∀ (f : (SplitBC.standardParabolic (b := b) F c₁).sections
        (unramifiedTwist π (splitBCBlockValuation F b c₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀))
      (y : SplitBC.points b n F.Carrier),
      (SplitBC.standardParabolic (b := b) F c₁).eval
          (s.act (r.act (unramifiedTwist π (splitBCBlockValuation F b c₁)
            ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀)))
          (s.normalizedOperator (r.act (unramifiedTwist π (splitBCBlockValuation F b c₁)
              ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀)) Rπ' B.second
            (r.normalizedOperator (unramifiedTwist π (splitBCBlockValuation F b c₁)
              ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) Rπ B.first f)) y =
        (SplitBC.standardParabolic (b := b) F c₁).eval
          (unramifiedTwist π (splitBCBlockValuation F b c₁)
            ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) f y

end Langlands.Endoscopy.GenericIntertwining
