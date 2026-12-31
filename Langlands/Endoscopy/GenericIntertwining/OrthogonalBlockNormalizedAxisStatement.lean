import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalNormalizedConjugationStatement
import Langlands.Endoscopy.GenericIntertwining.FullOrthogonalLeviParameter
import Langlands.Endoscopy.GenericIntertwining.EvenOrthogonalTemperedInduction
import Langlands.Endoscopy.GenericIntertwining.ClassicalStandardLift
import Langlands.Endoscopy.GenericIntertwining.ClassicalTemperedPackets
import Langlands.Endoscopy.GenericIntertwining.PadicProductLaws
import Langlands.Endoscopy.GLNormalization
import Langlands.Global.EvenOrthogonalGenericGlobalizationBelow
import Langlands.Global.EvenOrthogonalLocalGlobalCompatibility

/-! # Normalized operators on the imaginary axis for even orthogonal groups with a residual block -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ArthurNormalization Aubert.General
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open LocalFactor.PadicAbelian
open _root_.Langlands.Endoscopy.Classification _root_.Langlands.Endoscopy.Parameter
open Langlands.Correspondence Langlands.Weil.Local
open Langlands.Endoscopy.EvenOrthogonal (Cuts StandardFlag)
open Langlands.Endoscopy.EvenOrthogonal.MatrixModel (evenIndex points)
open Langlands.Global.EvenOrthogonalGroupScheme
open scoped Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.EvenOrthogonal.MatrixModel.PadicPoints
open scoped Langlands.Endoscopy.ClassicalTits.Even.PadicFull

universe u v w uP uA vL wL i g r o a y z

/-- The selected family is a holomorphic value of `r⁻¹ J` and satisfies identity and
multiplicativity for the parabolics with the given Levi.
The two conjuncts cover connected SO and full O with the same lower-degree system. -/
def OrthogonalBlockNormalizedAxisStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (m : ℕ) (d : F.Carrierˣ)
    (c : Cuts m) (η : Option (Quadratic (localWeilGroup F)))
    (ψ : HarmonicAnalysis.UnitaryAdditiveCharacter F.Carrier)
    (μF : SelfDualHaar (PadicField.canonicalTopologicalData F) ψ)
    (C : Conventions.{u,v} F (baseExtension F)) (cGL : FullMap.{u,uP,uA} F)
    (B : Type w) [Field B] [CharZero B] [Algebra F.Carrier B] (ρ : B)
    (hρ : ρ ^ 2 = algebraMap F.Carrier B d.val)
    (L : LocalSystem.{u,vL,wL,i,g,r,o,a} (localWeilGroup F))
    (eL : PacketPointIdentifications F d η L)
    (ψL : (evenIndex (m - c.last) η : Classification.Index (Quadratic (localWeilGroup F))).Param)
    (X : Weight (m + 1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n)
    (pair : Weight (m + 1) → Pair.{u,v} F (baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (ϖ : F.Carrierˣ)
    {W : c.ends → Type z} [∀ k, AddCommGroup (W k)] [∀ k, Module ℂ (W k)]
    (τ : ∀ k : c.ends, Representation ℂ (GL (Fin (c.width k)) F.Carrier) (W k)),
    IsFullCorrespondence F cGL → IsBaseCharacter F ψ C.ψ →
    F.canonicalTopologicalData.ord (ϖ : F.Carrier) = 1 →
    let recF := GLNormalization.artinMap F cGL
    let N := 2 * m + 2
    TemperedStandardLiftBelow F ψ.complex recF L N →
    ComponentTemperedPacketsBelow L N →
    EvenOrthogonal.MatrixModel.TemperedInductionBelow.{u,uP,uA,vL,wL,i,g,r,o,a,z,w}
      F d η ρ recF L eL N →
    EvenOrthogonalGenericGlobalizationBelow.{u,z,uP,uA} F d N →
    IsLocalGlobalCompatible.{u,uP,uA,vL,wL,i,g,r,o,a,z} F d η recF L eL N →
    let s : StandardFlag m d := ⟨c, none⟩
    let q : ℝ := F.canonicalTopologicalData.residueCardinality
    let t := Units.map (algebraMap F.Carrier B).toMonoidHom ϖ
    (let std := fun e : StandardFlag m d => EvenOrthogonal.MatrixModel.standardParabolic F e
     let M := (std s).M
     let S := parabolicsWithLevi std M
     let shape := SelfDualBlocks.shape (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells s))
     let H := evenOrthogonalBlockValuation F s
     let A := Even.frame m d ρ hρ
     let D := Even.level s ρ
     ∀ (wt : Fin shape.length → ClassicalTits.Lattice (m + 1)) (K : Subgroup (points m d))
       {V : Type y} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M V)
       {U : Type z} [AddCommGroup U] [Module ℂ U]
       (σ : Representation ℂ (points (m - c.last) d) U)
       (J : ∀ z, SameLeviFamily M (unramifiedTwist π H q z)),
       σ.IsIrreducible →
       EvenOrthogonal.MatrixModel.IsTemperedBlockLeviParameter F s ρ recF L η ψL
         (eL (m - c.last) ψL) X π τ σ →
       BlockPairs D X pair → ExponentsMatch A D H q q t wt →
       IsCompact (K : Set (points m d)) → IsOpen (K : Set (points m d)) →
       (∀ P ∈ S, ∀ g : points m d, ∃ x ∈ P.P, ∃ k ∈ K, g = x * k) →
       let πs := unramifiedTwist π H q
       let r := normalizingFactor std M C (frameWeightData A D wt pair cont)
       letI : ∀ P Q : LeviParabolic M, MeasurableSpace (WeylQuotient P.N Q.N 1) :=
         fun _ _ => borel _
       SameLeviFamily.MeromorphicOn K S πs J →
       SameLeviFamily.RealizesOn S πs (evenOrthogonalArthurMeasure F m d μF) J →
       (∀ s₀ : Fin shape.length → ℂ, (∀ j, (s₀ j).re = 0) →
         SameLeviFamily.IsNormalizedValue K S πs J r s₀
           (SameLeviFamily.normalizedValue K S πs J r s₀)) ∧
       SameLeviFamily.SourceAxisLaws K S πs J r) ∧
    (∀ (hf : Even.FullParabolicStatement.{u})
        (eO : ((L.table (evenIndex (m - c.last) η).extension).group
          ((evenIndex (m - c.last) η).key ψL)).X ≃ₜ* Even.fullPoints (m - c.last) d),
     (∀ x, (eL (m - c.last) ψL x).val = (eO x.val).val) →
     let std := fun e : StandardFlag m d => Even.fullParabolic hf F e
     let M := (std s).M
     let S := parabolicsWithLevi std M
     let shape := SelfDualBlocks.shape (SplitBC.cutLabel .sp (EvenOrthogonal.MatrixModel.cells (Even.stableFlag s)))
     let H := fullOrthogonalBlockValuation hf F s
     let A := Even.fullFrame m d ρ hρ
     let D := Even.fullLevel s ρ
     ∀ (wt : Fin shape.length → ClassicalTits.Lattice (m + 1)) (K : Subgroup (Even.fullPoints m d))
       {V : Type y} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ M V)
       {U : Type z} [AddCommGroup U] [Module ℂ U]
       (σ : Representation ℂ (Even.fullPoints (m - c.last) d) U)
       (J : ∀ z, SameLeviFamily M (unramifiedTwist π H q z)),
       σ.IsIrreducible →
       EvenOrthogonal.MatrixModel.IsTemperedFullBlockLeviParameter F s ρ recF L η ψL
         eO X π τ σ →
       BlockPairs D X pair → ExponentsMatch A D H q q t wt →
       IsCompact (K : Set (Even.fullPoints m d)) → IsOpen (K : Set (Even.fullPoints m d)) →
       (∀ P ∈ S, ∀ g : Even.fullPoints m d, ∃ x ∈ P.P, ∃ k ∈ K, g = x * k) →
       let πs := unramifiedTwist π H q
       let r := normalizingFactor std M C (frameWeightData A D wt pair cont)
       letI : ∀ P Q : LeviParabolic M, MeasurableSpace (WeylQuotient P.N Q.N 1) :=
         fun _ _ => borel _
       SameLeviFamily.MeromorphicOn K S πs J →
       SameLeviFamily.RealizesOn S πs (fullOrthogonalArthurMeasure F m d μF) J →
       (∀ s₀ : Fin shape.length → ℂ, (∀ j, (s₀ j).re = 0) →
         SameLeviFamily.IsNormalizedValue K S πs J r s₀
           (SameLeviFamily.normalizedValue K S πs J r s₀)) ∧
       SameLeviFamily.SourceAxisLaws K S πs J r)

end Langlands.Endoscopy.GenericIntertwining
