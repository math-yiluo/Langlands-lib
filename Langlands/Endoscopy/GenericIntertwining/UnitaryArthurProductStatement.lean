import Langlands.Endoscopy.GenericIntertwining.ClassicalModelProductStatement
import Langlands.Endoscopy.GenericIntertwining.UnitaryNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversions
import Langlands.Endoscopy.GenericIntertwining.PadicBaseFrame

/-! # Products of normalized Weyl operators built from Arthur's operators on quasi-split unitary groups

Proposition 1.7.2 of AGIKMS v3 on the matrix model `QuasiSplitUnitary.points F E₀ b n` of the
quasi-split unitary group of a quadratic extension `E₀/F` of p-adic fields, for the normalized
operators `κ L(x̃) ∘ R_{x̃⁻¹Ex̃|D}(π_{s₀})` whose same-Levi part is the value at `s₀` of Arthur's
normalized family `r_{Q'|Q}(s)⁻¹ J_{Q'|Q}(π_s)` (Arthur's measures, normalizing factors of
weight data). The multiplicativity of that value on the parabolic decompositions of the Levi
subgroup is a hypothesis; the conjugation relation is the one stated in
`UnitaryNormalizedConjugationStatement`.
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
  Langlands.Endoscopy.SplitBC.PadicPoints Langlands.Endoscopy.QuasiSplitUnitary.PadicPoints

universe u v w a y

/-- Proposition 1.7.2 of AGIKMS v3 on quasi-split unitary groups for Arthur's normalized
same-Levi operators at a parameter `s₀`, assuming their multiplicativity on `P(M)`. -/
def UnitaryArthurProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E₀ : PadicField.{w} p)
    [Algebra F.Carrier E₀.Carrier] [Algebra.IsQuadraticExtension F.Carrier E₀.Carrier]
    [IsScalarTower (Padic p) F.Carrier E₀.Carrier]
    (ψ : AdditiveCharacter F (baseExtension F))
    (C : PadicClassical.Constants.{u,v} F (baseExtension F) ψ)
    {ψF : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψF)
    (N : Conventions.{u,v} F (baseExtension F))
    (b : SplitBC.Family) (n : ℕ) (c₁ c₂ c₃ : Cuts n)
    (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c₁)).length → ClassicalTits.Lattice (SplitBC.size b n))
    (pair : Weight (SplitBC.size b n) → Pair.{u,v} F (baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (K : Subgroup (QuasiSplitUnitary.points F E₀ b n)),
    letI := PadicClassical.baseAlgebra F F.Carrier
    letI : Algebra (baseExtension F).field E₀.Carrier :=
      ((algebraMap F.Carrier E₀.Carrier).comp
        (algebraMap (baseExtension F).field F.Carrier)).toAlgebra
    Form (Unitary.level b c₁) →
  ∀ (w w' : Signed (SplitBC.size b n)), (Unitary.frame F E₀ b n).Allows w →
    (Unitary.frame F E₀ b n).Allows w' → w.valid .linear →
    (Unitary.level b c₁).Relative (Unitary.level b c₂) w → (Unitary.level b c₂).Relative (Unitary.level b c₃) w' →
  ∀ (P : Path (Weight (SplitBC.size b n))) (x : (Unitary.level b c₁).splitCenter)
    (c : Weight (SplitBC.size b n) → (Unitary.level b c₁).splitCenter) (A R : Path (Lattice (SplitBC.size b n))),
    ClassicalWeight.Realizes (Unitary.level b c₁) (Unitary.level b c₂) (Unitary.level b c₃) w w' P x c →
    ClassicalFold.Realizes (Unitary.level b c₁) (Unitary.level b c₂) (Unitary.level b c₃) w w' A R →
  ∀ (S : PadicClassical.Splitting F (baseExtension F) ψ),
    (S = .split → ∀ α, (Unitary.level b c₁).galois.act α = α) →
  ∀ {m : ℕ} (φ : Pair.{u,v} F (baseExtension F)), φ.toFiniteRepresentation.IsContinuous →
  ∀ (ρ : φ →ₗ[ℂ] Mat m) (ξ : Fin m → Lattice (SplitBC.size b n)) (τ : Lattice (SplitBC.size b n) →+ Additive ℂˣ)
    (Mo : Model (Unitary.level b c₁) P C.w S.sign ρ ξ τ)
    (hs : ∀ β, IsStable φ (fibre (Unitary.level b c₁) ρ ξ β))
    (J : PadicClassical.Parameter.{u,v} ψ C.w (Unitary.level b c₁) P),
    J.pair = (fun β => subpair (fibre (Unitary.level b c₁) ρ ξ β) (hs β)) → J.pinned = Mo.diagram.pin →
    J.splitting = S → J.torus = τ →
  ∀ (r : Lift (QuasiSplitUnitary.standardParabolic F E₀ b c₁) (QuasiSplitUnitary.standardParabolic F E₀ b c₂))
    (s : Lift (QuasiSplitUnitary.standardParabolic F E₀ b c₂) (QuasiSplitUnitary.standardParabolic F E₀ b c₃))
    (t : Lift (QuasiSplitUnitary.standardParabolic F E₀ b c₁) (QuasiSplitUnitary.standardParabolic F E₀ b c₃)),
    (Unitary.frame F E₀ b n).Pinned (Unitary.level b c₁) (Unitary.level b c₂)
      (QuasiSplitUnitary.standardParabolic F E₀ b c₁) (QuasiSplitUnitary.standardParabolic F E₀ b c₂) w r.rep →
    (Unitary.frame F E₀ b n).Pinned (Unitary.level b c₂) (Unitary.level b c₃)
      (QuasiSplitUnitary.standardParabolic F E₀ b c₂) (QuasiSplitUnitary.standardParabolic F E₀ b c₃) w' s.rep →
    (Unitary.frame F E₀ b n).Pinned (Unitary.level b c₁) (Unitary.level b c₃)
      (QuasiSplitUnitary.standardParabolic F E₀ b c₁) (QuasiSplitUnitary.standardParabolic F E₀ b c₃)
      (w'.comp w) t.rep →
  ∀ (pr : LiftProduct r s t) {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M V)
    (Jπ : ∀ z, SameLeviFamily (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M
      (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
        ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) z))
    (Jπ' : ∀ z, SameLeviFamily (QuasiSplitUnitary.standardParabolic F E₀ b c₂).M
      (r.act (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
        ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) z)))
    (s₀ : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c₁)).length → ℂ),
    IsCompact (K : Set (QuasiSplitUnitary.points F E₀ b n)) →
    IsOpen (K : Set (QuasiSplitUnitary.points F E₀ b n)) → r.rep ∈ K →
    (∀ Q ∈ parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
        (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M,
      ∀ g : QuasiSplitUnitary.points F E₀ b n, ∃ q ∈ Q.P, ∃ k ∈ K, g = q * k) →
    Langlands.IsAdmissible π → π.IsIrreducible →
    GLBlocks.Occurs.{u,v,a,u,w,w,y} p (Unitary.level b c₁) (baseExtension F).field (Unitary.frame F E₀ b n)
      (QuasiSplitUnitary.standardParabolic F E₀ b c₁) τ
      (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
        ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) s₀) →
    letI : ∀ Q Q' : LeviParabolic (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    letI : ∀ Q Q' : LeviParabolic (QuasiSplitUnitary.standardParabolic F E₀ b c₂).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
          (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M)
        (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
          ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ)) Jπ →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
          (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M)
        (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
          ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ))
        (unitaryArthurMeasure F E₀ b n μF) Jπ →
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
          (QuasiSplitUnitary.standardParabolic F E₀ b c₂).M)
        (fun z => r.act (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
          ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) z)) Jπ' →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
          (QuasiSplitUnitary.standardParabolic F E₀ b c₂).M)
        (fun z => r.act (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
          ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) z))
        (unitaryArthurMeasure F E₀ b n μF) Jπ' →
    let Rπ := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
        (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M)
      (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
        ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ)) Jπ
      (fun z => normalizingFactor (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
        (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M N
        (frameWeightData (Unitary.frame F E₀ b n) (Unitary.level b c₁) wt pair cont) z) s₀
    let Rπ' := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
        (QuasiSplitUnitary.standardParabolic F E₀ b c₂).M)
      (fun z => r.act (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
        ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) z)) Jπ'
      (fun z => normalizingFactor (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
        (QuasiSplitUnitary.standardParabolic F E₀ b c₂).M N
        (frameWeightData (Unitary.frame F E₀ b n) (Unitary.level b c₂) (fun i => w.act (wt i))
          (fun β => pair ((weightTransport w).symm β))
          (fun β => cont ((weightTransport w).symm β))) z) s₀
    Rπ.MultiplicativeOn
        (parabolicsWithLevi (fun d => QuasiSplitUnitary.standardParabolic F E₀ b d)
          (QuasiSplitUnitary.standardParabolic F E₀ b c₁).M) →
    let B := J.factors R C.e C.ε C.system C.μ C.Φ
    t.normalizedOperator
        (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
          ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) s₀) Rπ B.direct =
      ((QuasiSplitUnitary.standardParabolic F E₀ b c₃).map
          (pr.cast (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
            ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) s₀))).comp
        ((s.normalizedOperator (r.act (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
            ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) s₀)) Rπ' B.second).comp
          (r.normalizedOperator (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
            ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) s₀) Rπ B.first))

end Langlands.Endoscopy.GenericIntertwining
