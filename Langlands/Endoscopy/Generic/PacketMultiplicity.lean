import Langlands.Endoscopy.Generic.GermGeometry

/-! # Multiplicity one from the total regular germ coefficient -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Whittaker

universe g i v o k r

/-- Compact Whittaker tests give natural coefficients before any multiplicity assumption.
A total coefficient of norm one forces one generic member and proportionality of
Whittaker functionals on every member. -/
def PacketMultiplicityStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] [μ.IsMulRightInvariant]
    {I : Type i} [Fintype I] {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) [ContinuousSMul G A.Y]
    {b : ℕ} (f : A.Y → Fin b → F) (a : O) (U : Subgroup G) (χ : U →* ℂˣ),
    A.OrbitFiber f →
    WhittakerLattices.{g,0,0,r} μ U χ ψ A.symm A.nondeg A.dY A.e (A.x a) (A.D.regular a) A.D.dim →
    ∃ d : I → ℕ, (∀ i, A.D.coeff i a = (d i : ℂ)) ∧
      (‖∑ i, A.D.coeff i a‖ = 1 →
        GermModel.AtOrbit.{g,i,v,o,k,r} A a U χ ∧
        (∀ i, A.D.coeff i a = indicator (Nontrivial (functionals U χ (π.rep i)))) ∧
        ∃! i, Nontrivial (functionals U χ (π.rep i)))

end Langlands.Endoscopy.Generic

#check Langlands.Endoscopy.Generic.PacketMultiplicityStatement
