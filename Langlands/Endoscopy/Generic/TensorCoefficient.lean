import Langlands.Endoscopy.Generic.TensorGerm
import Langlands.Endoscopy.Generic.Product

/-! # Whittaker coefficients in the external product germ -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered HarmonicAnalysis HarmonicAnalysis.UnitConjugation MeasureTheory Whittaker

universe g h i j v w o p k l r s

section
variable {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {μ : Measure G} [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {ν : Measure H} [ν.IsHaarMeasure]
    {I : Type i} {J : Type j} {π : CharacterFamily.{g,i,v} G I} {σ : CharacterFamily.{h,j,w} H J}
    (adm : ∀ i j, IsAdmissible (MixedProductTensor.external (π.rep i) (σ.rep j)))
    (irr : ∀ i j, (MixedProductTensor.external (π.rep i) (σ.rep j)).IsIrreducible)
    {O : Type o} {P : Type p} [Fintype O] [Fintype P]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) (B : GermModel.{h,j,w,p,l} ψ ν σ P)

/-- Fourier data and local expansion for the product of two given models. -/
structure TensorExpansion where
  symm : (prodBilinForm A.β B.β).IsSymm
  nondeg : (prodBilinForm A.β B.β).Nondegenerate
  d : AdditiveHaarMeasure (A.Y × B.Y)
  measure : d.measure = A.dY.measure.prod B.dY.measure
  expansion :
    letI := t2Space_of_finiteDimensional F A.Y
    letI := t2Space_of_finiteDimensional F B.Y
    letI := secondCountableTopology_of_finiteDimensional F A.Y
    letI := secondCountableTopology_of_finiteDimensional F B.Y
    let D := tensorGermData A.D B.D
    D.AtOne (μ.prod ν) (tensorFamily π σ adm irr) (A.e.prod B.e)
        (pairingFourierSB ψ symm nondeg d) ∧
      (∀ a, SquareHomogeneous F (D.regular a) D.dim) ∧
      (∀ b, SquareHomogeneous F (D.lower b) (D.lowerDim b))

variable {adm irr A B} in
/-- Model in product coordinates, with the componentwise action. -/
def TensorExpansion.model (T : TensorExpansion adm irr A B) :
    GermModel ψ (μ.prod ν) (tensorFamily π σ adm irr) (O × P) := by
  let := t2Space_of_finiteDimensional F A.Y
  let := t2Space_of_finiteDimensional F B.Y
  let := secondCountableTopology_of_finiteDimensional F A.Y
  let := secondCountableTopology_of_finiteDimensional F B.Y
  exact {
    Y := A.Y × B.Y
    act := {
      smul := fun g x => (g.1 • x.1, g.2 • x.2)
      one_smul := fun x => Prod.ext (one_smul G x.1) (one_smul H x.2)
      mul_smul := fun g h x => Prod.ext (mul_smul g.1 h.1 x.1) (mul_smul g.2 h.2 x.2) }
    β := prodBilinForm A.β B.β
    symm := T.symm
    nondeg := T.nondeg
    dY := T.d
    D := tensorGermData A.D B.D
    x := fun a => (A.x a.1, B.x a.2)
    e := A.e.prod B.e
    zero := ⟨A.zero, B.zero⟩
    one := Prod.ext A.one B.one
    germ := T.expansion.1
    reg := T.expansion.2.1
    lower := T.expansion.2.2 }
end

/-- The regular coefficient of an external tensor product is the indicator
of a Whittaker model for the product datum, using lattices on each factor. -/
def TensorCoefficientStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] [μ.IsMulRightInvariant]
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    (ν : Measure H) [ν.IsHaarMeasure] [ν.Regular] [ν.IsMulRightInvariant]
    {I : Type i} {J : Type j} (π : CharacterFamily.{g,i,v} G I) (σ : CharacterFamily.{h,j,w} H J)
    (adm : ∀ i j, IsAdmissible (MixedProductTensor.external (π.rep i) (σ.rep j)))
    (irr : ∀ i j, (MixedProductTensor.external (π.rep i) (σ.rep j)).IsIrreducible)
    {O : Type o} {P : Type p} [Fintype O] [Fintype P]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) (B : GermModel.{h,j,w,p,l} ψ ν σ P),
    ∃ T : TensorExpansion adm irr A B,
      ∀ a b (U : Subgroup G) (N : Subgroup H) (χ : U →* ℂˣ) (ξ : N →* ℂˣ),
      GermModel.AtOrbit.{g,i,v,o,k,r} A a U χ → GermModel.AtOrbit.{h,j,w,p,l,s} B b N ξ →
      ∀ c, T.model.D.coeff c (a,b) = indicator (Nontrivial (functionals (U.prod N)
        (prodCharacter χ ξ) ((tensorFamily π σ adm irr).rep c)))

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.TensorCoefficientStatement
