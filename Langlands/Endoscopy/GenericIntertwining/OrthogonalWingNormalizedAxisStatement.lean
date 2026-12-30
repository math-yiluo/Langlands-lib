import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalLeviParameter
import Langlands.Endoscopy.GLNormalization
import Langlands.Endoscopy.GenericIntertwining.PadicProductLaws

/-! # Normalized values and multiplicativity for wing Levis of split even orthogonal groups -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Aubert.General
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open Langlands.Endoscopy.Parameter Langlands.Correspondence
open Langlands.Endoscopy.EvenOrthogonal (Cuts StandardFlag)
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open scoped Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v w uP uA y z

/-- Normalized values and multiplicativity for the connected and full split even orthogonal
matrix groups when all inducing factors are general linear. In the full group
`IsTemperedFullWingLeviParameter` excludes the flags with a final cut at `m`. -/
def OrthogonalWingNormalizedAxisStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (c : Cuts m) (a : {a : F.Carrier // a ^ 2 = d.val})
    (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier)
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    (C : Conventions.{u,v} F (baseExtension F)) (cGL : FullMap.{u,uP,uA} F)
    (L : Type w) [Field L] [CharZero L] [Algebra F.Carrier L] (ρ : L)
    (hρ : ρ ^ 2 = algebraMap F.Carrier L d.val)
    (X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
    (pair : Weight (m + 1) → Pair.{u,v} F (baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (ϖ : F.Carrierˣ)
    {W : c.finish.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.finish.ends, Representation ℂ (GL (Fin (c.finish.width k)) F.Carrier) (W k)),
    IsFullCorrespondence F cGL → IsBaseCharacter F ψ C.ψ →
    F.canonicalTopologicalData.ord (ϖ : F.Carrier) = 1 →
    let s : StandardFlag m d := ⟨c, some a⟩
    let q : ℝ := F.canonicalTopologicalData.residueCardinality
    let t := Units.map (algebraMap F.Carrier L).toMonoidHom ϖ
    (let std := fun e : StandardFlag m d => EvenOrthogonal.MatrixModel.standardParabolic F e
     let M := (std s).M
     let S := parabolicsWithLevi std M
     let B := SelfDualBlocks.shape (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells s))
     let H := evenOrthogonalBlockValuation F s
     let A := Even.frame m d ρ hρ
     let D := Even.level s ρ
     ∀ (wt : Fin B.length → ClassicalTits.Lattice (m + 1))
       (K : Subgroup (EvenOrthogonal.MatrixModel.points m d))
       {V : Type y} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M V)
       (J : ∀ z, SameLeviFamily M (unramifiedTwist π H q z)),
       EvenOrthogonal.MatrixModel.IsTemperedWingLeviParameter F c a ρ
         (GLNormalization.artinMap F cGL) X π τ →
       BlockPairs D X pair → ExponentsMatch A D H q q t wt →
       IsCompact (K : Set (EvenOrthogonal.MatrixModel.points m d)) →
       IsOpen (K : Set (EvenOrthogonal.MatrixModel.points m d)) →
       (∀ P ∈ S, ∀ g : EvenOrthogonal.MatrixModel.points m d, ∃ x ∈ P.P, ∃ k ∈ K, g = x * k) →
       let πs := unramifiedTwist π H q
       let r := normalizingFactor std M C (frameWeightData A D wt pair cont)
       letI : ∀ P Q : LeviParabolic M, MeasurableSpace (WeylQuotient P.N Q.N 1) :=
         fun _ _ => borel _
       SameLeviFamily.MeromorphicOn K S πs J →
       SameLeviFamily.RealizesOn S πs (evenOrthogonalArthurMeasure F m d μF) J →
       (∀ s₀ : Fin B.length → ℂ, (∀ j, (s₀ j).re = 0) →
         SameLeviFamily.IsNormalizedValue K S πs J r s₀
           (SameLeviFamily.normalizedValue K S πs J r s₀)) ∧
       SameLeviFamily.SourceAxisLaws K S πs J r) ∧
    (∀ hf : Even.FullParabolicStatement.{u},
     let std := fun e : StandardFlag m d => Even.fullParabolic hf F e
     let M := (std s).M
     let S := parabolicsWithLevi std M
     let B := SelfDualBlocks.shape (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells (Even.stableFlag s)))
     let H := fullOrthogonalBlockValuation hf F s
     let A := Even.fullFrame m d ρ hρ
     let D := Even.fullLevel s ρ
     ∀ (wt : Fin B.length → ClassicalTits.Lattice (m + 1))
       (K : Subgroup (Even.fullPoints m d))
       {V : Type y} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M V)
       (J : ∀ z, SameLeviFamily M (unramifiedTwist π H q z)),
       EvenOrthogonal.MatrixModel.IsTemperedFullWingLeviParameter F c a ρ
         (GLNormalization.artinMap F cGL) X π τ →
       BlockPairs D X pair → ExponentsMatch A D H q q t wt →
       IsCompact (K : Set (Even.fullPoints m d)) →
       IsOpen (K : Set (Even.fullPoints m d)) →
       (∀ P ∈ S, ∀ g : Even.fullPoints m d, ∃ x ∈ P.P, ∃ k ∈ K, g = x * k) →
       let πs := unramifiedTwist π H q
       let r := normalizingFactor std M C (frameWeightData A D wt pair cont)
       letI : ∀ P Q : LeviParabolic M, MeasurableSpace (WeylQuotient P.N Q.N 1) :=
         fun _ _ => borel _
       SameLeviFamily.MeromorphicOn K S πs J →
       SameLeviFamily.RealizesOn S πs (fullOrthogonalArthurMeasure F m d μF) J →
       (∀ s₀ : Fin B.length → ℂ, (∀ j, (s₀ j).re = 0) →
         SameLeviFamily.IsNormalizedValue K S πs J r s₀
           (SameLeviFamily.normalizedValue K S πs J r s₀)) ∧
       SameLeviFamily.SourceAxisLaws K S πs J r)

end Langlands.Endoscopy.GenericIntertwining
