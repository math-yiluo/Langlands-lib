import Langlands.Endoscopy.GenericIntertwining.PadicProductLaws
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalWingTemperedProductStatement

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
open _root_.Langlands.Endoscopy.Classification Weil.Local Parameter
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open scoped Classical Langlands.PadicField.CanonicalLocalField
  Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
  Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v w y uP uA z

/-- The product of shifted normalized Weyl operators on imaginary parameters
and on a common dense open set, assuming the source same-Levi laws. -/
def FullOrthogonalWingMeromorphicProductStatement : Prop :=
  ∀ (hf : FullParabolicStatement.{u}) {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : AdditiveCharacter F (baseExtension F))
    (C : PadicClassical.Constants.{u,v} F (baseExtension F) ψ)
    (m : ℕ) (d : F.Carrierˣ) (c₀ : Cuts m) (a : {a : F.Carrier // a ^ 2 = d.val})
    (f₂ f₃ : StandardFlag m d)
    (L : Type w) [Field L] [CharZero L] [Algebra F.Carrier L] (ρ : L)
    (hρ : ρ ^ 2 = algebraMap F.Carrier L d)
    (wt : Fin (SelfDualBlocks.shape
      (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells (stableFlag (⟨c₀, some a⟩ : StandardFlag m d))))).length →
        ClassicalTits.Lattice (m + 1))
    (pair : Weight (m + 1) → Pair.{u,v} F (baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (K : Subgroup (fullPoints m d)),
    letI := PadicClassical.baseAlgebra F F.Carrier
    letI : Algebra (baseExtension F).field L :=
      ((algebraMap F.Carrier L).comp (algebraMap (baseExtension F).field F.Carrier)).toAlgebra
    Form (fullLevel (⟨c₀, some a⟩ : StandardFlag m d) ρ) →
  ∀ (w w' : Signed (m + 1)), (fullLevel (⟨c₀, some a⟩ : StandardFlag m d) ρ).Relative (fullLevel f₂ ρ) w →
  ∀ (P : Path (Weight (m + 1))) (x : (fullLevel (⟨c₀, some a⟩ : StandardFlag m d) ρ).splitCenter)
    (c : Weight (m + 1) → (fullLevel (⟨c₀, some a⟩ : StandardFlag m d) ρ).splitCenter) (A R : Path (ClassicalTits.Lattice (m + 1))),
    ClassicalWeight.Realizes (fullLevel (⟨c₀, some a⟩ : StandardFlag m d) ρ) (fullLevel f₂ ρ) (fullLevel f₃ ρ) w w' P x c →
    ClassicalFold.Realizes (fullLevel (⟨c₀, some a⟩ : StandardFlag m d) ρ) (fullLevel f₂ ρ) (fullLevel f₃ ρ) w w' A R →
  ∀ (h : (fullFrame m d ρ hρ).Realizes (fullLevel (⟨c₀, some a⟩ : StandardFlag m d) ρ)
      (fullParabolic hf F (⟨c₀, some a⟩ : StandardFlag m d)) (baseExtension F).field)
    {r : Lift (fullParabolic hf F (⟨c₀, some a⟩ : StandardFlag m d))
      (fullParabolic hf F f₂)}
    {s : Lift (fullParabolic hf F f₂)
      (fullParabolic hf F f₃)}
    {t : Lift (fullParabolic hf F (⟨c₀, some a⟩ : StandardFlag m d))
      (fullParabolic hf F f₃)}
    (q : Correction h w w' r s t),
    (fullFrame m d ρ hρ).read r.rep = ClassicalTits.matrix .even L w →
  ∀ {V : Type y} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (fullParabolic hf F (⟨c₀, some a⟩ : StandardFlag m d)).M V)
    (Jπ : ∀ z, SameLeviFamily (fullParabolic hf F (⟨c₀, some a⟩ : StandardFlag m d)).M
      (unramifiedTwist π (fullOrthogonalBlockValuation hf F (⟨c₀, some a⟩ : StandardFlag m d))
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z))
    (Jπ' : ∀ z, SameLeviFamily (fullParabolic hf F f₂).M
      (r.act (unramifiedTwist π (fullOrthogonalBlockValuation hf F (⟨c₀, some a⟩ : StandardFlag m d))
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z))),
    (∀ e : StandardFlag m d, IsClosed ((fullParabolic hf F e).P : Set (fullPoints m d)) ∧
      Continuous (fullParabolic hf F e).split.projection) →
    IsCompact (K : Set (fullPoints m d)) →
    IsOpen (K : Set (fullPoints m d)) → r.rep ∈ K → s.rep ∈ K → t.rep ∈ K →
    ChamberDistance (parabolicsWithLevi (fun e => fullParabolic hf F e) (fullParabolic hf F (⟨c₀, some a⟩ : StandardFlag m d)).M)
      (chamberDistance (fun e => fullParabolic hf F e) (fullParabolic hf F (⟨c₀, some a⟩ : StandardFlag m d)).M) →
    (∀ Q ∈ parabolicsWithLevi (fun e => fullParabolic hf F e)
        (fullParabolic hf F (⟨c₀, some a⟩ : StandardFlag m d)).M,
      ∀ g : fullPoints m d, ∃ q ∈ Q.P, ∃ k ∈ K, g = q * k) →
    Langlands.IsAdmissible π → π.IsIrreducible →
  ∀ (cGL : FullMap.{u,uP,uA} F), IsFullCorrespondence F cGL →
  ∀ (X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
    {W : c₀.finish.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c₀.finish.ends, Representation ℂ (GL (Fin (c₀.finish.width k)) F.Carrier) (W k)),
    EvenOrthogonal.MatrixModel.IsTemperedFullWingLeviParameter F c₀ a ρ
      (GLNormalization.artinMap F cGL) X
      π τ →
    letI : ∀ Q Q' : LeviParabolic (fullParabolic hf F (⟨c₀, some a⟩ : StandardFlag m d)).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    letI : ∀ Q Q' : LeviParabolic (fullParabolic hf F f₂).M,
        MeasurableSpace (WeylQuotient Q.N Q'.N 1) := fun _ _ => borel _
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun e => fullParabolic hf F e)
          (fullParabolic hf F (⟨c₀, some a⟩ : StandardFlag m d)).M)
        (unramifiedTwist π (fullOrthogonalBlockValuation hf F (⟨c₀, some a⟩ : StandardFlag m d))
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ)) Jπ →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun e => fullParabolic hf F e)
          (fullParabolic hf F (⟨c₀, some a⟩ : StandardFlag m d)).M)
        (unramifiedTwist π (fullOrthogonalBlockValuation hf F (⟨c₀, some a⟩ : StandardFlag m d))
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ))
        (fullOrthogonalArthurMeasure F m d C.groundMeasure) Jπ →
    SameLeviFamily.MeromorphicOn K
        (parabolicsWithLevi (fun e => fullParabolic hf F e)
          (fullParabolic hf F f₂).M)
        (fun z => r.act (unramifiedTwist π (fullOrthogonalBlockValuation hf F (⟨c₀, some a⟩ : StandardFlag m d))
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z)) Jπ' →
    SameLeviFamily.RealizesOn
        (parabolicsWithLevi (fun e => fullParabolic hf F e)
          (fullParabolic hf F f₂).M)
        (fun z => r.act (unramifiedTwist π (fullOrthogonalBlockValuation hf F (⟨c₀, some a⟩ : StandardFlag m d))
          ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ) z))
        (fullOrthogonalArthurMeasure F m d C.groundMeasure) Jπ' →
    let S₀ := (parabolicsWithLevi (fun e => fullParabolic hf F e)
        (fullParabolic hf F (⟨c₀, some a⟩ : StandardFlag m d)).M)
    let T₀ := (parabolicsWithLevi (fun e => fullParabolic hf F e)
        (fullParabolic hf F f₂).M)
    let σ₀ := (unramifiedTwist π (fullOrthogonalBlockValuation hf F (⟨c₀, some a⟩ : StandardFlag m d))
        ((PadicField.canonicalTopologicalData F).residueCardinality : ℝ))
    let ϱ₀ := normalizingFactor (fun e => fullParabolic hf F e)
        (fullParabolic hf F (⟨c₀, some a⟩ : StandardFlag m d)).M C.conventions
        (frameWeightData (fullFrame m d ρ hρ) (fullLevel (⟨c₀, some a⟩ : StandardFlag m d) ρ) wt pair cont)
    let ϱ₁ := normalizingFactor (fun e => fullParabolic hf F e)
        (fullParabolic hf F f₂).M C.conventions
        (frameWeightData (fullFrame m d ρ hρ) (fullLevel f₂ ρ) (fun i => w.act (wt i))
          (fun β => pair ((weightTransport w).symm β))
          (fun β => cont ((weightTransport w).symm β)))
    SameLeviFamily.SourceAxisLaws K S₀ σ₀ Jπ ϱ₀ →
    BlockPairs (fullLevel (⟨c₀, some a⟩ : StandardFlag m d) ρ) X pair →
    LiftProduct.IsMeromorphicProduct q.p K S₀ T₀ σ₀ Jπ Jπ' ϱ₀ ϱ₁
      (fun z => (PadicClassical.arrowAt C (fullLevel (⟨c₀, some a⟩ : StandardFlag m d) ρ) (fullLevel f₂ ρ) .split pair cont w wt z : ℂ))
      (fun z => (PadicClassical.arrowAt C (fullLevel f₂ ρ) (fullLevel f₃ ρ) .split
              (fun β => pair ((weightTransport w).symm β)) (fun β => cont ((weightTransport w).symm β)) w' (fun i => w.act (wt i)) z : ℂ))
      (fun z => (PadicClassical.arrowAt C (fullLevel (⟨c₀, some a⟩ : StandardFlag m d) ρ) (fullLevel f₃ ρ) .split pair cont (w'.comp w) wt z : ℂ))

end Langlands.Endoscopy.GenericIntertwining
