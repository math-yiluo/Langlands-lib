import Langlands.Endoscopy.GenericIntertwining.EvenResidualTorus
import Langlands.Endoscopy.GenericIntertwining.SplitBCOccurrences
import Langlands.Endoscopy.Classical.TitsEvenAction

/-! # From the standard parameter on a type D flag to the returning weight spaces -/

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight Correspondence Weil.Local Parameter ArtinBlocks GLBlocks
open EvenOrthogonal (StandardFlag)
open EvenOrthogonal.MatrixModel _root_.Langlands.Endoscopy.Classification
open ArthurNormalization LiftScalar
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open scoped Langlands.PadicField.CanonicalLocalField Classical

universe u v q

/-- Matrix parameters on the oriented intervals of the even flag chart.
A residual packet supplies the zero-weight parameter when residual axes remain. -/
def EvenBlocks.ChartData {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ}
    {d : F.Carrierˣ} (s : StandardFlag m d) {K : Type q} [Field K] [Algebra F.Carrier K] (r : K)
    (X : Weight (m+1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n) : Prop :=
  let c := Even.chartCuts s
  let L := Even.level s r
  (∀ (k : c.ends) (i : Fin (m+1)), c.start k ≤ i.val → i.val < k.val →
    ∃ φ φ' : LRep .nonarchimedean (ClassicalReflection.Tower.base F) (c.width k),
      X (restrict L (wingAxis s r i)) = ⟨_,φ⟩ ∧ X (restrict L (-wingAxis s r i)) = ⟨_,φ'⟩ ∧
      lClassOf φ' = lClassOf (dualL φ)) ∧
  ((c.last = m+1 ∧ (X 0).1 = 0) ∨
    ∃ (k : ℕ) (η : Option (Quadratic (localWeilGroup F))), c.last + k = m ∧
      IsDiscriminantCharacter F d η ∧ ∃ (π : (evenIndex k η).Param)
        (φ₀ : LRep .nonarchimedean (ClassicalReflection.Tower.base F) (evenIndex k η).degree)
        (φ : LRep .nonarchimedean (evenIndex k η).Weil (evenIndex k η).degree),
        X 0 = ⟨_,φ₀⟩ ∧ RepresentsTemperedParameter (evenIndex k η) π φ ∧
        ∀ (g : (evenIndex k η).Weil) (x : SL₂),
          φ.val (g,x) = φ₀.val (baseWeilEquiv F (CoTempered.ground _ g),x))

/-- The signed diagram and the standard blocks give the prescribed parameter
on the returning fibres together with coordinates for each chart interval. -/
def EvenChartParameterStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {m : ℕ} {d : F.Carrierˣ}
    (s : StandardFlag m d) {K : Type q} [Field K] [Algebra F.Carrier K] (r : K) (b : Bool),
    let L : Levi .even (m+1) := { Even.level s r with extended := b }
    let c := Even.chartCuts s
    L.Standard → ∀ (P : Path (Weight (m+1))), P.P₁ = positiveWeights L →
  ∀ (X : Weight (m+1) → Σ n : ℕ, LRep .nonarchimedean (ClassicalReflection.Tower.base F) n),
    EvenBlocks.ChartData F s r X → ∀ (pair : Weight (m+1) → Pair.{u,v} F (baseExtension F)),
    BlockPairs L X pair → (∀ β, (pair β).toFiniteRepresentation.IsContinuous) →
  ∀ (ψ : AdditiveCharacter F (baseExtension F)) (C : PadicClassical.Constants.{u,v} F (baseExtension F) ψ)
    (z : AlgebraicClosure F.Carrier), z ^ 2 = algebraMap F.Carrier _ d.val →
  ∀ S : PadicClassical.Splitting F (baseExtension F) ψ, S.ForDiscriminant d z →
    ∃ J : PadicClassical.Parameter.{u,v} ψ C.w L P,
      J.splitting = S ∧ J.pair = pair ∧
      ∀ (k : c.ends) (i : Fin (m+1)), c.start k ≤ i.val → i.val < k.val →
        Coordinates J.torus (∑ j, wingAxis s r (slot c k j))
          ((X (restrict L (wingAxis s r i))).2.val (C.w⁻¹,1))

end Langlands.Endoscopy.GenericIntertwining
