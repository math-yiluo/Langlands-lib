import Langlands.Endoscopy.Tempered.InducedGermStatement

/-! # A distinguished Whittaker orbit for the split source -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Whittaker
open Langlands.Endoscopy.Generic Induction

universe g i j x v o k r

/-- Isolate the distinguished orbit and obtain the functional bound at
each occurrence of every Weyl-fixed induction. -/
def InducedOrbitStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {L : Type g} [Group L] [TopologicalSpace L]
    (P : Subgroup G) (q : P →* L) (δ : SmoothCharacter ℂ P)
    (U : Subgroup G) (χ : U →* ℂˣ) (N : Subgroup L) (ξ : N →* ℂˣ),
    InducedWhittaker.Cells P q δ U χ N ξ →
    ∀ {J : Type j} [Fintype J] (ρ : CharacterFamily.{g,j,v} L J) (W : L ≃* L),
    (∀ b, IsSmooth ((ρ.rep b).comp q)) →
    (∀ b, Nontrivial (functionals N ξ (ρ.rep b)) →
      Module.finrank ℂ (functionals N ξ (ρ.rep b)) = 1) →
    let R := fixedInduction P q δ ρ W
    ∀ (D : ∀ b, Splitting.{g,max g v,x,i} (R b)) {O : Type o} [Fintype O]
      (A : GermModel.{g,max j i,x,o,k} ψ μ (occurrenceFamily D) O)
      [ContinuousSMul G A.Y] {m : ℕ} (f : A.Y → Fin m → F) (a : O),
      A.OrbitFiber f →
      WhittakerLattices.{g,0,0,r} μ U χ ψ A.symm A.nondeg A.dY A.e (A.x a)
        (A.D.regular a) A.D.dim →
      A.Orbital ∧ (∀ b, InvariantOrbital G (A.x b) (A.D.regular b)) ∧
        GermModel.AtOrbit.{g,max j i,x,o,k,r} A a U χ

end Langlands.Endoscopy.Tempered
