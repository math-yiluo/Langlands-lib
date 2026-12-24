import Langlands.Endoscopy.Generic.GermTest
import Langlands.Endoscopy.Generic.ExternalTrace
import Langlands.HarmonicAnalysis.Distribution.TensorProduct
import Langlands.HarmonicAnalysis.UnitConjugation.SelfDualPiStatement

/-! # The character germ on a product endoscopic group -/

noncomputable section
open scoped TensorProduct
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory

universe g h i j v w o p k l

/-- The regular terms come from two regular terms. Every other pair has
strictly smaller total dimension. -/
def tensorGermData {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    [T2Space Y] [T2Space Z] {I : Type i} {J : Type j} {O : Type o} {P : Type p}
    [Fintype O] [Fintype P] (D : CharacterGerm.{i,0,o,k} I Y O)
    (E : CharacterGerm.{j,0,p,l} J Z P) : CharacterGerm (I × J) (Y × Z) (O × P) where
  K := (D.K × P) ⊕ (O × E.K) ⊕ (D.K × E.K)
  regular a := Distribution.tensor (D.regular a.1) (E.regular a.2)
  coeff a r := D.coeff a.1 r.1 * E.coeff a.2 r.2
  dim := D.dim + E.dim
  lower
    | .inl b => Distribution.tensor (D.lower b.1) (E.regular b.2)
    | .inr (.inl b) => Distribution.tensor (D.regular b.1) (E.lower b.2)
    | .inr (.inr b) => Distribution.tensor (D.lower b.1) (E.lower b.2)
  lowerCoeff a
    | .inl b => D.lowerCoeff a.1 b.1 * E.coeff a.2 b.2
    | .inr (.inl b) => D.coeff a.1 b.1 * E.lowerCoeff a.2 b.2
    | .inr (.inr b) => D.lowerCoeff a.1 b.1 * E.lowerCoeff a.2 b.2
  lowerDim
    | .inl b => D.lowerDim b.1 + E.dim
    | .inr (.inl b) => D.dim + E.lowerDim b.2
    | .inr (.inr b) => D.lowerDim b.1 + E.lowerDim b.2
  smaller := by
    rintro (b | b | b)
    · exact Nat.add_lt_add_right (D.smaller b.1) _
    · exact Nat.add_lt_add_left (E.smaller b.2) _
    · exact Nat.add_lt_add (D.smaller b.1) (E.smaller b.2)

/-- The external tensor products with their product indices. -/
def tensorFamily {G : Type g} [Group G] [TopologicalSpace G]
    {H : Type h} [Group H] [TopologicalSpace H] {I : Type i} {J : Type j}
    (π : CharacterFamily.{g,i,v} G I) (σ : CharacterFamily.{h,j,w} H J)
    (adm : ∀ i j, IsAdmissible (MixedProductTensor.external (π.rep i) (σ.rep j)))
    (irr : ∀ i j, (MixedProductTensor.external (π.rep i) (σ.rep j)).IsIrreducible) :
    CharacterFamily (G × H) (I × J) where
  V a := π.V a.1 ⊗[ℂ] σ.V a.2
  rep a := MixedProductTensor.external (π.rep a.1) (σ.rep a.2)
  adm a := adm a.1 a.2
  irr a := irr a.1 a.2

/-- Multiplication of the expansions gives a local expansion in the product
chart with the orthogonal sum form and the product measure. -/
def TensorGermStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure]
    {I : Type i} {J : Type j} (π : CharacterFamily.{g,i,v} G I) (σ : CharacterFamily.{h,j,w} H J)
    (adm : ∀ i j, IsAdmissible (MixedProductTensor.external (π.rep i) (σ.rep j)))
    (irr : ∀ i j, (MixedProductTensor.external (π.rep i) (σ.rep j)).IsIrreducible)
    {O : Type o} {P : Type p} [Fintype O] [Fintype P]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) (B : GermModel.{h,j,w,p,l} ψ ν σ P),
    letI := t2Space_of_finiteDimensional F A.Y
    letI := t2Space_of_finiteDimensional F B.Y
    letI := secondCountableTopology_of_finiteDimensional F A.Y
    letI := secondCountableTopology_of_finiteDimensional F B.Y
    let D := tensorGermData A.D B.D
    let β := prodBilinForm A.β B.β
    ∃ (hs : β.IsSymm) (hn : β.Nondegenerate) (d : AdditiveHaarMeasure (A.Y × B.Y)),
      d.measure = A.dY.measure.prod B.dY.measure ∧
      D.AtOne (μ.prod ν) (tensorFamily π σ adm irr) (A.e.prod B.e)
        (pairingFourierSB ψ hs hn d) ∧
      (∀ a, SquareHomogeneous F (D.regular a) D.dim) ∧
      (∀ b, SquareHomogeneous F (D.lower b) (D.lowerDim b))

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.TensorGermStatement
