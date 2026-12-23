import Langlands.Endoscopy.GenericIntertwining.ClassicalProductStatement
import Langlands.Endoscopy.GenericIntertwining.EvenLeviScalar
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversions
import Langlands.Endoscopy.GenericIntertwining.PadicBaseFrame

/-! # Products of Arthur's normalized Weyl operators on quasi-split `SO_{2m+2}` for tempered representations

Proposition 1.7.2 of AGIKMS v3 on the matrix model `EvenOrthogonal.MatrixModel.points m d` of
quasi-split `SO_{2m+2}` over a p-adic field `F`, for a standard flag without wing and an
irreducible representation `π` of its Levi subgroup whose unramified twist `π_{s₀}` has a
tempered Levi parameter (`EvenOrthogonal.MatrixModel.IsTemperedBlockLeviParameter`). The
same-Levi parts are the values at `s₀` of Arthur's normalized family `r_{Q'|Q}(s)⁻¹ J_{Q'|Q}(π_s)`;
their multiplicativity on the parabolic decompositions of the Levi subgroup is a hypothesis. The
scalars are those of any parameter datum whose pairs are the block pairs of the Levi parameter of
`π_{s₀}` and whose splitting is the one of the discriminant `d`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open _root_.Langlands.Endoscopy.LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.CommonClosureWeilDeligne LocalFactor.NonabelianSystem VirtualRepresentation
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned PadicLift
open ClassicalMatrix CentralBlocks MatrixWeight OppositeRoot
open ArthurNormalization Aubert.General Correspondence WeilDeligneRepresentation.LinearAlgebra
open EvenOrthogonal (Cuts StandardFlag)
open EvenOrthogonal.MatrixModel (evenIndex)
open _root_.Langlands.Endoscopy.Classification Weil.Local Parameter
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints

universe u v w y uP uA vL wL i g r o a z

/-- Proposition 1.7.2 of AGIKMS v3 on quasi-split `SO_{2m+2}` at an unramified twist `π_{s₀}`
with a tempered Levi parameter, for a standard flag without wing, Tits lifts with a Tits
correction and Arthur's normalized same-Levi operators at `s₀`, assuming their multiplicativity
on `P(M)`; the scalars are those of the block pairs of the Levi parameter of `π_{s₀}` and of the
splitting of the discriminant. -/
def EvenOrthogonalTemperedProductStatement : Prop :=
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
  ∀ (h : (Even.frame m d ρ hρ).Realizes (Even.level f₁ ρ)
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
  ∀ (cGL : FullMap.{u,uP,uA} F), IsFullCorrespondence F cGL →
  ∀ (Λ : LocalSystem.{u,vL,wL,i,g,r,o,a} (localWeilGroup F))
    (η : Option (Quadratic (localWeilGroup F)))
    (ψL : (evenIndex (m - f₁.cuts.last) η : Classification.Index (Quadratic (localWeilGroup F))).Param)
    (e : ((Λ.table (evenIndex (m - f₁.cuts.last) η :
        Classification.Index (Quadratic (localWeilGroup F))).extension).group
      ((evenIndex (m - f₁.cuts.last) η :
        Classification.Index (Quadratic (localWeilGroup F))).key ψL)).identity.toSubgroup ≃ₜ*
      EvenOrthogonal.MatrixModel.points (m - f₁.cuts.last) d)
    (X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
    {W : f₁.cuts.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : f₁.cuts.ends, Representation ℂ (GL (Fin (f₁.cuts.width k)) F.Carrier) (W k))
    {Uσ : Type z} [AddCommGroup Uσ] [Module ℂ Uσ]
    (σ : Representation ℂ (EvenOrthogonal.MatrixModel.points (m - f₁.cuts.last) d) Uσ),
    EvenOrthogonal.MatrixModel.IsTemperedBlockLeviParameter F f₁ ρ (GLNormalization.artinMap F cGL)
      Λ η ψL e X
      (unramifiedTwist π (evenOrthogonalBlockValuation F f₁)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) τ σ →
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
  ∀ (ζ : AlgebraicClosure F.Carrier), ζ ^ 2 = algebraMap F.Carrier _ d.val →
  ∀ J : PadicClassical.Parameter.{u,v} ψ C.w (Even.level f₁ ρ) P,
    BlockPairs (Even.level f₁ ρ) X J.pair → J.splitting.ForDiscriminant d ζ →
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
