import Langlands.Endoscopy.GenericIntertwining.ClassicalProductStatement
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversions
import Langlands.Endoscopy.GenericIntertwining.PadicBaseFrame

/-! # Products of Arthur's normalized Weyl operators on quasi-split `SO_{2m+2}` for Tits corrections

Proposition 1.7.2 of AGIKMS v3 on the matrix model `EvenOrthogonal.MatrixModel.points m d` of
quasi-split `SO_{2m+2}` over a p-adic field `F`, in the form of `ClassicalProductStatement`: the
frame `Even.frame m d ρ hρ` over a field `L` containing a square root `ρ` of `d`, a realization
of the Levi level over the base field, a Tits correction of the lifts and the central character
of `π` on the split centre. The same-Levi parts are the values at `s₀` of Arthur's normalized
family `r_{Q'|Q}(s)⁻¹ J_{Q'|Q}(π_s)`; their multiplicativity on the parabolic decompositions of
the Levi subgroup is a hypothesis, and the conjugation relation is the one stated in
`EvenOrthogonalNormalizedConjugationStatement`.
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
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v w y

/-- Proposition 1.7.2 of AGIKMS v3 on quasi-split `SO_{2m+2}` for a Tits correction of the
lifts and Arthur's normalized same-Levi operators at a parameter `s₀`, assuming their
multiplicativity on `P(M)`. -/
def EvenOrthogonalArthurCorrectionProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : AdditiveCharacter F (baseExtension F))
    (C : PadicClassical.Constants.{u,v} F (baseExtension F) ψ)
    {ψF : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψF)
    (N : Conventions.{u,v} F (baseExtension F))
    (m : ℕ) (d : F.Carrierˣ) (f₁ f₂ f₃ : StandardFlag m d)
    (L : Type w) [Field L] [CharZero L] [Algebra F.Carrier L] (ρ : L)
    (hρ : ρ ^ 2 = algebraMap F.Carrier L d)
    (wt : Fin (SelfDualBlocks.shape
      (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells f₁))).length →
        ClassicalTits.Lattice (m + 1))
    (pair : Weight (m + 1) → Pair.{u,v} F (baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (K : Subgroup (EvenOrthogonal.MatrixModel.points m d)),
    letI := PadicClassical.baseAlgebra F F.Carrier
    letI : Algebra (baseExtension F).field L :=
      ((algebraMap F.Carrier L).comp (algebraMap (baseExtension F).field F.Carrier)).toAlgebra
    Form (Even.level f₁ ρ) →
  ∀ (w w' : Signed (m + 1)), (Even.level f₁ ρ).Relative (Even.level f₂ ρ) w →
  ∀ (P : Path (Weight (m + 1))) (x : (Even.level f₁ ρ).splitCenter)
    (c : Weight (m + 1) → (Even.level f₁ ρ).splitCenter) (A R : Path (ClassicalTits.Lattice (m + 1))),
    ClassicalWeight.Realizes (Even.level f₁ ρ) (Even.level f₂ ρ) (Even.level f₃ ρ) w w' P x c →
    ClassicalFold.Realizes (Even.level f₁ ρ) (Even.level f₂ ρ) (Even.level f₃ ρ) w w' A R →
  ∀ (J : PadicClassical.Parameter.{u,v} ψ C.w (Even.level f₁ ρ) P)
    (h : (Even.frame m d ρ hρ).Realizes (Even.level f₁ ρ)
      (EvenOrthogonal.MatrixModel.standardParabolic F f₁) (baseExtension F).field)
    {r : Lift (EvenOrthogonal.MatrixModel.standardParabolic F f₁)
      (EvenOrthogonal.MatrixModel.standardParabolic F f₂)}
    {s : Lift (EvenOrthogonal.MatrixModel.standardParabolic F f₂)
      (EvenOrthogonal.MatrixModel.standardParabolic F f₃)}
    {t : Lift (EvenOrthogonal.MatrixModel.standardParabolic F f₁)
      (EvenOrthogonal.MatrixModel.standardParabolic F f₃)}
    (q : Correction h w w' r s t),
    (Even.frame m d ρ hρ).read r.rep = ClassicalTits.matrix .even L w →
  ∀ {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (EvenOrthogonal.MatrixModel.standardParabolic F f₁).M V)
    (Jπ : ∀ z, SameLeviFamily (EvenOrthogonal.MatrixModel.standardParabolic F f₁).M
      (unramifiedTwist π (evenOrthogonalBlockValuation F f₁)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z))
    (Jπ' : ∀ z, SameLeviFamily (EvenOrthogonal.MatrixModel.standardParabolic F f₂).M
      (r.act (unramifiedTwist π (evenOrthogonalBlockValuation F f₁)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z)))
    (s₀ : Fin (SelfDualBlocks.shape
      (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells f₁))).length → ℂ),
    IsCompact (K : Set (EvenOrthogonal.MatrixModel.points m d)) →
    IsOpen (K : Set (EvenOrthogonal.MatrixModel.points m d)) → r.rep ∈ K →
    (∀ Q ∈ parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
        (EvenOrthogonal.MatrixModel.standardParabolic F f₁).M,
      ∀ g : EvenOrthogonal.MatrixModel.points m d, ∃ q ∈ Q.P, ∃ k ∈ K, g = q * k) →
    Langlands.IsAdmissible π → π.IsIrreducible →
    (∀ (y : (Even.level f₁ ρ).splitCenter) (v : V),
      π (Frame.eval h y (-1)) v = ((J.torus y.val).toMul : ℂ) • v) →
    letI : ∀ Q Q' : LeviParabolic (EvenOrthogonal.MatrixModel.standardParabolic F f₁).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    letI : ∀ Q Q' : LeviParabolic (EvenOrthogonal.MatrixModel.standardParabolic F f₂).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
          (EvenOrthogonal.MatrixModel.standardParabolic F f₁).M)
        (unramifiedTwist π (evenOrthogonalBlockValuation F f₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) Jπ →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
          (EvenOrthogonal.MatrixModel.standardParabolic F f₁).M)
        (unramifiedTwist π (evenOrthogonalBlockValuation F f₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ))
        (evenOrthogonalArthurMeasure F m d μF) Jπ →
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
          (EvenOrthogonal.MatrixModel.standardParabolic F f₂).M)
        (fun z => r.act (unramifiedTwist π (evenOrthogonalBlockValuation F f₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z)) Jπ' →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
          (EvenOrthogonal.MatrixModel.standardParabolic F f₂).M)
        (fun z => r.act (unramifiedTwist π (evenOrthogonalBlockValuation F f₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z))
        (evenOrthogonalArthurMeasure F m d μF) Jπ' →
    let Rπ := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
        (EvenOrthogonal.MatrixModel.standardParabolic F f₁).M)
      (unramifiedTwist π (evenOrthogonalBlockValuation F f₁)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) Jπ
      (fun z => normalizingFactor (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
        (EvenOrthogonal.MatrixModel.standardParabolic F f₁).M N
        (frameWeightData (Even.frame m d ρ hρ) (Even.level f₁ ρ) wt pair cont) z) s₀
    let Rπ' := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
        (EvenOrthogonal.MatrixModel.standardParabolic F f₂).M)
      (fun z => r.act (unramifiedTwist π (evenOrthogonalBlockValuation F f₁)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z)) Jπ'
      (fun z => normalizingFactor (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
        (EvenOrthogonal.MatrixModel.standardParabolic F f₂).M N
        (frameWeightData (Even.frame m d ρ hρ) (Even.level f₂ ρ) (fun i => w.act (wt i))
          (fun β => pair ((weightTransport w).symm β))
          (fun β => cont ((weightTransport w).symm β))) z) s₀
    Rπ.MultiplicativeOn
        (parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
          (EvenOrthogonal.MatrixModel.standardParabolic F f₁).M) →
    let B := J.factors R C.e C.ε C.system C.μ C.Φ
    t.normalizedOperator
        (unramifiedTwist π (evenOrthogonalBlockValuation F f₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) Rπ B.direct =
      ((EvenOrthogonal.MatrixModel.standardParabolic F f₃).map
          (q.p.cast (unramifiedTwist π (evenOrthogonalBlockValuation F f₁)
            ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀))).comp
        ((s.normalizedOperator (r.act (unramifiedTwist π (evenOrthogonalBlockValuation F f₁)
            ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀)) Rπ' B.second).comp
          (r.normalizedOperator (unramifiedTwist π (evenOrthogonalBlockValuation F f₁)
            ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) Rπ B.first))

end Langlands.Endoscopy.GenericIntertwining
