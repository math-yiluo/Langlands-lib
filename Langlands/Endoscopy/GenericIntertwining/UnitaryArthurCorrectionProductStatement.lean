import Langlands.Endoscopy.GenericIntertwining.ClassicalProductStatement
import Langlands.Endoscopy.GenericIntertwining.UnitaryNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversions
import Langlands.Endoscopy.GenericIntertwining.PadicBaseFrame

/-! # Products of Arthur's normalized Weyl operators on quasi-split unitary groups for Tits corrections

Proposition 1.7.2 of AGIKMS v3 on the matrix model `QuasiSplitUnitary.points F E₀ b n` of the
quasi-split unitary group of a quadratic extension `E₀/F` of p-adic fields, in the form of
`ClassicalProductStatement`: a realization of the Levi level over the base field, a Tits
correction of the lifts and the central character of `π` on the split centre. The same-Levi
parts are the values at `s₀` of Arthur's normalized family `r_{Q'|Q}(s)⁻¹ J_{Q'|Q}(π_s)`; their
multiplicativity on the parabolic decompositions of the Levi subgroup is a hypothesis, and the
conjugation relation is the one stated in `UnitaryNormalizedConjugationStatement`.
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

universe u v w y

/-- Proposition 1.7.2 of AGIKMS v3 on quasi-split unitary groups for a Tits correction of the
lifts and Arthur's normalized same-Levi operators at a parameter `s₀`, assuming their
multiplicativity on `P(M)`. -/
def UnitaryArthurCorrectionProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E₀ : PadicField.{w} p)
    [Algebra F.Carrier E₀.Carrier] [Algebra.IsQuadraticExtension F.Carrier E₀.Carrier]
    [IsScalarTower (Padic p) F.Carrier E₀.Carrier]
    (ψ : AdditiveCharacter F (baseExtension F))
    (C : PadicClassical.Constants.{u,v} F (baseExtension F) ψ)
    {ψF : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψF)
    (N : Conventions.{u,v} F (baseExtension F))
    (b : SplitBC.Family) (n : ℕ) (c₁ c₂ c₃ : Cuts n)
    (wt : Fin (SelfDualBlocks.shape (SplitBC.cutLabel b c₁)).length →
      ClassicalTits.Lattice (SplitBC.size b n))
    (pair : Weight (SplitBC.size b n) → Pair.{u,v} F (baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (K : Subgroup (QuasiSplitUnitary.points F E₀ b n)),
    letI := PadicClassical.baseAlgebra F F.Carrier
    letI : Algebra (baseExtension F).field E₀.Carrier :=
      ((algebraMap F.Carrier E₀.Carrier).comp
        (algebraMap (baseExtension F).field F.Carrier)).toAlgebra
    Form (Unitary.level b c₁) →
  ∀ (w w' : Signed (SplitBC.size b n)), w.valid .linear →
    (Unitary.level b c₁).Relative (Unitary.level b c₂) w →
  ∀ (P : Path (Weight (SplitBC.size b n))) (x : (Unitary.level b c₁).splitCenter)
    (c : Weight (SplitBC.size b n) → (Unitary.level b c₁).splitCenter)
    (A R : Path (ClassicalTits.Lattice (SplitBC.size b n))),
    ClassicalWeight.Realizes (Unitary.level b c₁) (Unitary.level b c₂) (Unitary.level b c₃) w w' P x c →
    ClassicalFold.Realizes (Unitary.level b c₁) (Unitary.level b c₂) (Unitary.level b c₃) w w' A R →
  ∀ (J : PadicClassical.Parameter.{u,v} ψ C.w (Unitary.level b c₁) P)
    (h : (Unitary.frame F E₀ b n).Realizes (Unitary.level b c₁) (QuasiSplitUnitary.standardParabolic F E₀ b c₁)
      (baseExtension F).field)
    {r : Lift (QuasiSplitUnitary.standardParabolic F E₀ b c₁) (QuasiSplitUnitary.standardParabolic F E₀ b c₂)}
    {s : Lift (QuasiSplitUnitary.standardParabolic F E₀ b c₂) (QuasiSplitUnitary.standardParabolic F E₀ b c₃)}
    {t : Lift (QuasiSplitUnitary.standardParabolic F E₀ b c₁) (QuasiSplitUnitary.standardParabolic F E₀ b c₃)}
    (q : Correction h w w' r s t),
    (Unitary.frame F E₀ b n).read r.rep = ClassicalTits.matrix .linear E₀.Carrier w →
  ∀ {V : Type y} [AddCommGroup V] [Module ℂ V]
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
    (∀ (y : (Unitary.level b c₁).splitCenter) (v : V),
      π (Frame.eval h y (-1)) v = ((J.torus y.val).toMul : ℂ) • v) →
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
          (q.p.cast (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
            ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) s₀))).comp
        ((s.normalizedOperator (r.act (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
            ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) s₀)) Rπ' B.second).comp
          (r.normalizedOperator (unramifiedTwist π (unitaryBlockValuation F E₀ b c₁)
            ((PadicField.canonicalTopologicalData E₀).residueCardinality : ℝ) s₀) Rπ B.first))

end Langlands.Endoscopy.GenericIntertwining
