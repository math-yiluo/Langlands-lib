import Langlands.Endoscopy.GenericIntertwining.ClassicalProductStatement
import Langlands.Endoscopy.GenericIntertwining.EvenLeviScalar
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.PadicArthurInversions
import Langlands.Endoscopy.GenericIntertwining.PadicBaseFrame

/-! # Products of Arthur's normalized Weyl operators on split `SO_{2m+2}` for tempered representations of wing Levi subgroups

Proposition 1.7.2 of AGIKMS v3 on the matrix model `EvenOrthogonal.MatrixModel.points m d` of
split `SO_{2m+2}` (`d = a²`) over a p-adic field `F`, for a standard flag `⟨c, some a⟩` with a
wing and an irreducible representation `π` of its Levi subgroup whose unramified twist `π_{s₀}`
has a tempered Levi parameter (`EvenOrthogonal.MatrixModel.IsTemperedWingLeviParameter`). The
same-Levi parts are the values at `s₀` of Arthur's normalized family `r_{Q'|Q}(s)⁻¹ J_{Q'|Q}(π_s)`;
their multiplicativity on the parabolic decompositions of the Levi subgroup is a hypothesis. The
scalars are those of any split parameter datum whose pairs are the block pairs of the Levi
parameter of `π_{s₀}`.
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

universe u v w y uP uA z

/-- Proposition 1.7.2 of AGIKMS v3 on split `SO_{2m+2}` at an unramified twist `π_{s₀}` with a
tempered Levi parameter, for a standard flag with a wing, Tits lifts with a Tits correction and
Arthur's normalized same-Levi operators at `s₀`, assuming their multiplicativity on `P(M)`; the
scalars are those of the block pairs of the Levi parameter of `π_{s₀}`. -/
def EvenOrthogonalWingTemperedProductStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : AdditiveCharacter F (baseExtension F))
    (C : PadicClassical.Constants.{u,v} F (baseExtension F) ψ)
    {ψF : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier}
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψF)
    (N : Conventions.{u,v} F (baseExtension F))
    (m : ℕ) (d : F.Carrierˣ) (c₀ : Cuts m) (a : {a : F.Carrier // a ^ 2 = d.val})
    (f₂ f₃ : StandardFlag m d)
    (L : Type w) [Field L] [CharZero L] [Algebra F.Carrier L] (ρ : L)
    (hρ : ρ ^ 2 = algebraMap F.Carrier L d)
    (wt : Fin (SelfDualBlocks.shape
      (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells (⟨c₀, some a⟩ : StandardFlag m d)))).length →
        ClassicalTits.Lattice (m + 1))
    (pair : Weight (m + 1) → Pair.{u,v} F (baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (K : Subgroup (EvenOrthogonal.MatrixModel.points m d)),
    letI := PadicClassical.baseAlgebra F F.Carrier
    letI : Algebra (baseExtension F).field L :=
      ((algebraMap F.Carrier L).comp (algebraMap (baseExtension F).field F.Carrier)).toAlgebra
    Form (Even.level (⟨c₀, some a⟩ : StandardFlag m d) ρ) →
  ∀ (w w' : Signed (m + 1)), (Even.level (⟨c₀, some a⟩ : StandardFlag m d) ρ).Relative (Even.level f₂ ρ) w →
  ∀ (P : Path (Weight (m + 1))) (x : (Even.level (⟨c₀, some a⟩ : StandardFlag m d) ρ).splitCenter)
    (c : Weight (m + 1) → (Even.level (⟨c₀, some a⟩ : StandardFlag m d) ρ).splitCenter) (A R : Path (ClassicalTits.Lattice (m + 1))),
    ClassicalWeight.Realizes (Even.level (⟨c₀, some a⟩ : StandardFlag m d) ρ) (Even.level f₂ ρ) (Even.level f₃ ρ) w w' P x c →
    ClassicalFold.Realizes (Even.level (⟨c₀, some a⟩ : StandardFlag m d) ρ) (Even.level f₂ ρ) (Even.level f₃ ρ) w w' A R →
  ∀ (h : (Even.frame m d ρ hρ).Realizes (Even.level (⟨c₀, some a⟩ : StandardFlag m d) ρ)
      (EvenOrthogonal.MatrixModel.standardParabolic F (⟨c₀, some a⟩ : StandardFlag m d)) (baseExtension F).field)
    {r : Lift (EvenOrthogonal.MatrixModel.standardParabolic F (⟨c₀, some a⟩ : StandardFlag m d))
      (EvenOrthogonal.MatrixModel.standardParabolic F f₂)}
    {s : Lift (EvenOrthogonal.MatrixModel.standardParabolic F f₂)
      (EvenOrthogonal.MatrixModel.standardParabolic F f₃)}
    {t : Lift (EvenOrthogonal.MatrixModel.standardParabolic F (⟨c₀, some a⟩ : StandardFlag m d))
      (EvenOrthogonal.MatrixModel.standardParabolic F f₃)}
    (q : Correction h w w' r s t),
    (Even.frame m d ρ hρ).read r.rep = ClassicalTits.matrix .even L w →
  ∀ {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (EvenOrthogonal.MatrixModel.standardParabolic F (⟨c₀, some a⟩ : StandardFlag m d)).M V)
    (Jπ : ∀ z, SameLeviFamily (EvenOrthogonal.MatrixModel.standardParabolic F (⟨c₀, some a⟩ : StandardFlag m d)).M
      (unramifiedTwist π (evenOrthogonalBlockValuation F (⟨c₀, some a⟩ : StandardFlag m d))
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z))
    (Jπ' : ∀ z, SameLeviFamily (EvenOrthogonal.MatrixModel.standardParabolic F f₂).M
      (r.act (unramifiedTwist π (evenOrthogonalBlockValuation F (⟨c₀, some a⟩ : StandardFlag m d))
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z)))
    (s₀ : Fin (SelfDualBlocks.shape
      (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells (⟨c₀, some a⟩ : StandardFlag m d)))).length → ℂ),
    IsCompact (K : Set (EvenOrthogonal.MatrixModel.points m d)) →
    IsOpen (K : Set (EvenOrthogonal.MatrixModel.points m d)) → r.rep ∈ K →
    (∀ Q ∈ parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
        (EvenOrthogonal.MatrixModel.standardParabolic F (⟨c₀, some a⟩ : StandardFlag m d)).M,
      ∀ g : EvenOrthogonal.MatrixModel.points m d, ∃ q ∈ Q.P, ∃ k ∈ K, g = q * k) →
    Langlands.IsAdmissible π → π.IsIrreducible →
  ∀ (cGL : FullMap.{u,uP,uA} F), IsFullCorrespondence F cGL →
  ∀ (X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
    {W : c₀.finish.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c₀.finish.ends, Representation ℂ (GL (Fin (c₀.finish.width k)) F.Carrier) (W k)),
    EvenOrthogonal.MatrixModel.IsTemperedWingLeviParameter F c₀ a ρ (GLNormalization.artinMap F cGL) X
      (unramifiedTwist π (evenOrthogonalBlockValuation F (⟨c₀, some a⟩ : StandardFlag m d))
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) τ →
    letI : ∀ Q Q' : LeviParabolic (EvenOrthogonal.MatrixModel.standardParabolic F (⟨c₀, some a⟩ : StandardFlag m d)).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    letI : ∀ Q Q' : LeviParabolic (EvenOrthogonal.MatrixModel.standardParabolic F f₂).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
          (EvenOrthogonal.MatrixModel.standardParabolic F (⟨c₀, some a⟩ : StandardFlag m d)).M)
        (unramifiedTwist π (evenOrthogonalBlockValuation F (⟨c₀, some a⟩ : StandardFlag m d))
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) Jπ →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
          (EvenOrthogonal.MatrixModel.standardParabolic F (⟨c₀, some a⟩ : StandardFlag m d)).M)
        (unramifiedTwist π (evenOrthogonalBlockValuation F (⟨c₀, some a⟩ : StandardFlag m d))
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ))
        (evenOrthogonalArthurMeasure F m d μF) Jπ →
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
          (EvenOrthogonal.MatrixModel.standardParabolic F f₂).M)
        (fun z => r.act (unramifiedTwist π (evenOrthogonalBlockValuation F (⟨c₀, some a⟩ : StandardFlag m d))
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z)) Jπ' →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
          (EvenOrthogonal.MatrixModel.standardParabolic F f₂).M)
        (fun z => r.act (unramifiedTwist π (evenOrthogonalBlockValuation F (⟨c₀, some a⟩ : StandardFlag m d))
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z))
        (evenOrthogonalArthurMeasure F m d μF) Jπ' →
    let Rπ := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
        (EvenOrthogonal.MatrixModel.standardParabolic F (⟨c₀, some a⟩ : StandardFlag m d)).M)
      (unramifiedTwist π (evenOrthogonalBlockValuation F (⟨c₀, some a⟩ : StandardFlag m d))
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) Jπ
      (fun z => normalizingFactor (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
        (EvenOrthogonal.MatrixModel.standardParabolic F (⟨c₀, some a⟩ : StandardFlag m d)).M N
        (frameWeightData (Even.frame m d ρ hρ) (Even.level (⟨c₀, some a⟩ : StandardFlag m d) ρ) wt pair cont) z) s₀
    let Rπ' := SameLeviFamily.normalizedValue K
      (parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
        (EvenOrthogonal.MatrixModel.standardParabolic F f₂).M)
      (fun z => r.act (unramifiedTwist π (evenOrthogonalBlockValuation F (⟨c₀, some a⟩ : StandardFlag m d))
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z)) Jπ'
      (fun z => normalizingFactor (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
        (EvenOrthogonal.MatrixModel.standardParabolic F f₂).M N
        (frameWeightData (Even.frame m d ρ hρ) (Even.level f₂ ρ) (fun i => w.act (wt i))
          (fun β => pair ((weightTransport w).symm β))
          (fun β => cont ((weightTransport w).symm β))) z) s₀
    Rπ.MultiplicativeOn
        (parabolicsWithLevi (fun e => EvenOrthogonal.MatrixModel.standardParabolic F e)
          (EvenOrthogonal.MatrixModel.standardParabolic F (⟨c₀, some a⟩ : StandardFlag m d)).M) →
  ∀ J : PadicClassical.Parameter.{u,v} ψ C.w (Even.level (⟨c₀, some a⟩ : StandardFlag m d) ρ) P,
    BlockPairs (Even.level (⟨c₀, some a⟩ : StandardFlag m d) ρ) X J.pair → J.splitting = .split →
    let B := J.factors R C.e C.ε C.system C.μ C.Φ
    t.normalizedOperator
        (unramifiedTwist π (evenOrthogonalBlockValuation F (⟨c₀, some a⟩ : StandardFlag m d))
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) Rπ B.direct =
      ((EvenOrthogonal.MatrixModel.standardParabolic F f₃).map
          (q.p.cast (unramifiedTwist π (evenOrthogonalBlockValuation F (⟨c₀, some a⟩ : StandardFlag m d))
            ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀))).comp
        ((s.normalizedOperator (r.act (unramifiedTwist π (evenOrthogonalBlockValuation F (⟨c₀, some a⟩ : StandardFlag m d))
            ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀)) Rπ' B.second).comp
          (r.normalizedOperator (unramifiedTwist π (evenOrthogonalBlockValuation F (⟨c₀, some a⟩ : StandardFlag m d))
            ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) s₀) Rπ B.first))

end Langlands.Endoscopy.GenericIntertwining
