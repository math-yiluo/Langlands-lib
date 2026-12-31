import Langlands.Endoscopy.Generic.GermGeometry
import Langlands.Endoscopy.Generic.WhittakerCosets
import Langlands.Endoscopy.Tempered.InducedWhittakerStatement

/-! # Sources of the individual bound at a regular orbit -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis Whittaker Induction
universe g i v o k r l

/-- Relevant double cosets, commutativity or a map from a proper induction with
Bruhat heredity and the individual Levi bound. -/
inductive WhittakerSource {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] (μ : Measure G) (U : Subgroup G) (χ : U →* ℂˣ)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : Prop where
  | cosets [NonarchimedeanGroup G] (closed : IsClosed (U : Set G)) (cont : Continuous χ)
      (h : RelevantCosets μ U χ)
  | commutative (h : ∀ a b : G, a * b = b * a)
  | induced [NonarchimedeanGroup G] (P : Subgroup G) (proper : P ≠ ⊤)
      {L : Type g} [Group L] (q : P →* L) (δ : SmoothCharacter ℂ P)
      (N : Subgroup L) (ξ : N →* ℂˣ)
      (cells : InducedWhittaker.Cells P q δ U χ N ξ)
      {W : Type l} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ L W)
      (smooth : IsSmooth (σ.comp q))
      (line : Nontrivial (functionals N ξ σ) → Module.finrank ℂ (functionals N ξ σ) = 1)
      (p : (normalizedSmoothInduced P δ (σ.comp q)).IntertwiningMap ρ) (hne : p ≠ 0)

/-- Read the regular coefficient on the given family from geometric
and lattice data with a separate source for the bound on each member. -/
def PacketOrbitStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {ψ : UnitaryAdditiveCharacter F}
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
    [μ.Regular] [μ.IsMulRightInvariant]
    {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) [ContinuousSMul G A.Y]
    {b : ℕ} (f : A.Y → Fin b → F),
    A.OrbitFiber f →
    A.D.InvariantFiber (G := G) f ∧ A.Orbital ∧
      (∀ c, InvariantOrbital G (A.x c) (A.D.regular c)) ∧
    ∀ (a : O) (U : Subgroup G) (χ : U →* ℂˣ),
      WhittakerLattices.{g,0,0,r} μ U χ ψ A.symm A.nondeg A.dY A.e (A.x a) (A.D.regular a) A.D.dim →
      (∀ j, WhittakerSource.{g,v,l} μ U χ (π.rep j)) →
      GermModel.AtOrbit.{g,i,v,o,k,r} A a U χ ∧
      ∀ j, A.D.coeff j a = indicator (Nontrivial (functionals U χ (π.rep j)))

end Langlands.Endoscopy.Generic
