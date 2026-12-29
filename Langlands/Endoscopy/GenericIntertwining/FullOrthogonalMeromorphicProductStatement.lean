import Langlands.Endoscopy.GenericIntertwining.PadicProductLaws
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalTemperedProductStatement

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open _root_.Langlands.Endoscopy.LocalFactor LocalFactor.CommonClosure LocalFactor.CommonClosureSpectral
open LocalFactor.CommonClosureWeilDeligne LocalFactor.NonabelianSystem VirtualRepresentation
open ClassicalTits LiftScalar ClassicalWeight ClassicalFold ClassicalPinned PadicLift
open ClassicalMatrix CentralBlocks MatrixWeight OppositeRoot
open ArthurNormalization Aubert.General Correspondence WeilDeligneRepresentation.LinearAlgebra
open EvenOrthogonal (Cuts StandardFlag)
open ClassicalTits.Even (fullPoints fullParabolic FullParabolicStatement fullFrame fullLevel
  stableFlag)
open EvenOrthogonal.MatrixModel (evenIndex)
open _root_.Langlands.Endoscopy.Classification Weil.Local Parameter
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
  Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v w y uP uA vL wL i g r o a z

/-- The product of shifted normalized Weyl operators on imaginary parameters
and on a common dense open set, assuming the source same-Levi laws. -/
def FullOrthogonalMeromorphicProductStatement : Prop :=
  ∀ (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : AdditiveCharacter F (baseExtension F))
    (C : PadicClassical.Constants.{u,v} F (baseExtension F) ψ)
    (m : ℕ) (d : F.Carrierˣ) (f₁ f₂ f₃ : StandardFlag m d)
    (L : Type w) [Field L] [CharZero L] [Algebra F.Carrier L] (ρ : L)
    (hρ : ρ ^ 2 = algebraMap F.Carrier L d)
    (wt : Fin (SelfDualBlocks.shape
      (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells (stableFlag f₁)))).length →
        ClassicalTits.Lattice (m + 1))
    (pair : Weight (m + 1) → Pair.{u,v} F (baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (K : Subgroup (fullPoints m d)),
    letI := PadicClassical.baseAlgebra F F.Carrier
    letI : Algebra (baseExtension F).field L :=
      ((algebraMap F.Carrier L).comp (algebraMap (baseExtension F).field F.Carrier)).toAlgebra
    Form (fullLevel f₁ ρ) →
  ∀ (w w' : Signed (m + 1)), (fullLevel f₁ ρ).Relative (fullLevel f₂ ρ) w →
  ∀ (P : Path (Weight (m + 1))) (x : (fullLevel f₁ ρ).splitCenter)
    (c : Weight (m + 1) → (fullLevel f₁ ρ).splitCenter) (A R : Path (ClassicalTits.Lattice (m + 1))),
    ClassicalWeight.Realizes (fullLevel f₁ ρ) (fullLevel f₂ ρ) (fullLevel f₃ ρ) w w' P x c →
    ClassicalFold.Realizes (fullLevel f₁ ρ) (fullLevel f₂ ρ) (fullLevel f₃ ρ) w w' A R →
    (f₁.wing = none ∧ f₁.cuts.last = m ∧ IsSquare d.val →
      (fullLevel f₁ ρ).FullRelative (fullLevel f₂ ρ) w ∧
        (fullLevel f₂ ρ).FullRelative (fullLevel f₃ ρ) w') →
  ∀ (h : (fullFrame m d ρ hρ).Realizes (fullLevel f₁ ρ)
      (fullParabolic hf F f₁) (baseExtension F).field)
    {r : Lift (fullParabolic hf F f₁)
      (fullParabolic hf F f₂)}
    {s : Lift (fullParabolic hf F f₂)
      (fullParabolic hf F f₃)}
    {t : Lift (fullParabolic hf F f₁)
      (fullParabolic hf F f₃)}
    (q : Correction h w w' r s t),
    (fullFrame m d ρ hρ).read r.rep = ClassicalTits.matrix .even L w →
  ∀ {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (fullParabolic hf F f₁).M V)
    (Jπ : ∀ z, SameLeviFamily (fullParabolic hf F f₁).M
      (unramifiedTwist π (fullOrthogonalBlockValuation hf F f₁)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z))
    (Jπ' : ∀ z, SameLeviFamily (fullParabolic hf F f₂).M
      (r.act (unramifiedTwist π (fullOrthogonalBlockValuation hf F f₁)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z))),
    (∀ e : StandardFlag m d, IsClosed ((fullParabolic hf F e).P : Set (fullPoints m d)) ∧
      Continuous (fullParabolic hf F e).split.projection) →
    IsCompact (K : Set (fullPoints m d)) →
    IsOpen (K : Set (fullPoints m d)) → r.rep ∈ K → s.rep ∈ K → t.rep ∈ K →
    ChamberDistance (parabolicsWithLevi (fun e => fullParabolic hf F e) (fullParabolic hf F f₁).M)
      (chamberDistance (fun e => fullParabolic hf F e) (fullParabolic hf F f₁).M) →
    (∀ Q ∈ parabolicsWithLevi (fun e => fullParabolic hf F e)
        (fullParabolic hf F f₁).M,
      ∀ g : fullPoints m d, ∃ q ∈ Q.P, ∃ k ∈ K, g = q * k) →
    Langlands.IsAdmissible π → π.IsIrreducible →
  ∀ (cGL : FullMap.{u,uP,uA} F), IsFullCorrespondence F cGL →
  ∀ (Λ : LocalSystem.{u,vL,wL,i,g,r,o,a} (localWeilGroup F))
    (η : Option (Quadratic (localWeilGroup F)))
    (ψL : (evenIndex (m - f₁.cuts.last) η : Classification.Index (Quadratic (localWeilGroup F))).Param)
    (e : ((Λ.table (evenIndex (m - f₁.cuts.last) η :
        Classification.Index (Quadratic (localWeilGroup F))).extension).group
      ((evenIndex (m - f₁.cuts.last) η :
        Classification.Index (Quadratic (localWeilGroup F))).key ψL)).X ≃ₜ*
      fullPoints (m - f₁.cuts.last) d)
    (X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
    {W : f₁.cuts.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : f₁.cuts.ends, Representation ℂ (GL (Fin (f₁.cuts.width k)) F.Carrier) (W k))
    {Uσ : Type z} [AddCommGroup Uσ] [Module ℂ Uσ]
    (σ : Representation ℂ (fullPoints (m - f₁.cuts.last) d) Uσ),
    EvenOrthogonal.MatrixModel.IsTemperedFullBlockLeviParameter F f₁ ρ
      (GLNormalization.artinMap F cGL) Λ η ψL e X
      π τ σ →
    letI : ∀ Q Q' : LeviParabolic (fullParabolic hf F f₁).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    letI : ∀ Q Q' : LeviParabolic (fullParabolic hf F f₂).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun e => fullParabolic hf F e)
          (fullParabolic hf F f₁).M)
        (unramifiedTwist π (fullOrthogonalBlockValuation hf F f₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) Jπ →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun e => fullParabolic hf F e)
          (fullParabolic hf F f₁).M)
        (unramifiedTwist π (fullOrthogonalBlockValuation hf F f₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ))
        (fullOrthogonalArthurMeasure F m d C.groundMeasure) Jπ →
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun e => fullParabolic hf F e)
          (fullParabolic hf F f₂).M)
        (fun z => r.act (unramifiedTwist π (fullOrthogonalBlockValuation hf F f₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z)) Jπ' →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun e => fullParabolic hf F e)
          (fullParabolic hf F f₂).M)
        (fun z => r.act (unramifiedTwist π (fullOrthogonalBlockValuation hf F f₁)
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z))
        (fullOrthogonalArthurMeasure F m d C.groundMeasure) Jπ' →
    let S₀ := (parabolicsWithLevi (fun e => fullParabolic hf F e)
        (fullParabolic hf F f₁).M)
    let T₀ := (parabolicsWithLevi (fun e => fullParabolic hf F e)
        (fullParabolic hf F f₂).M)
    let σ₀ := (unramifiedTwist π (fullOrthogonalBlockValuation hf F f₁)
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ))
    let ϱ₀ := normalizingFactor (fun e => fullParabolic hf F e)
        (fullParabolic hf F f₁).M C.conventions
        (frameWeightData (fullFrame m d ρ hρ) (fullLevel f₁ ρ) wt pair cont)
    let ϱ₁ := normalizingFactor (fun e => fullParabolic hf F e)
        (fullParabolic hf F f₂).M C.conventions
        (frameWeightData (fullFrame m d ρ hρ) (fullLevel f₂ ρ) (fun i => w.act (wt i))
          (fun β => pair ((weightTransport w).symm β))
          (fun β => cont ((weightTransport w).symm β)))
    SameLeviFamily.SourceAxisLaws K S₀ σ₀ Jπ ϱ₀ →
  ∀ (ζ : AlgebraicClosure F.Carrier), ζ ^ 2 = algebraMap F.Carrier _ d.val →
  ∀ S : PadicClassical.Splitting F (baseExtension F) ψ,
    BlockPairs (fullLevel f₁ ρ) X pair → S.ForDiscriminant d ζ →
    LiftProduct.IsMeromorphicProduct q.p K S₀ T₀ σ₀ Jπ Jπ' ϱ₀ ϱ₁
      (fun z => (PadicClassical.arrowAt C (fullLevel f₁ ρ) (fullLevel f₂ ρ) S pair cont w wt z : ℂ))
      (fun z => (PadicClassical.arrowAt C (fullLevel f₂ ρ) (fullLevel f₃ ρ) S
              (fun β => pair ((weightTransport w).symm β)) (fun β => cont ((weightTransport w).symm β)) w' (fun i => w.act (wt i)) z : ℂ))
      (fun z => (PadicClassical.arrowAt C (fullLevel f₁ ρ) (fullLevel f₃ ρ) S pair cont (w'.comp w) wt z : ℂ))

end Langlands.Endoscopy.GenericIntertwining
