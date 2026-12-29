import Langlands.TraceFormula.TwistedDiscrete.CountedDiscreteSpectrum

/-! # From elliptic eigenrow counting to multiplicity estimates in MW X.7.3 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Local.MultiplicityCounting

universe u v w

/-- Count inequivalent irreducibles with their full multiplicity at a
finite level. Allow a further decomposition into rows of bounded total
mass, with polynomial comparison of the two spectral sizes. -/
def Statement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    {hs : SmoothOfRelativeDimension d G.X.hom}
    {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (S : CountedDiscreteSpectrum hs ρ) (U : OpenSubgroup (FiniteAdelicGroupPoints F G))
    (hU : IsCompact (U : Set (FiniteAdelicGroupPoints F G))),
    let B := S.level U hU
    (∀ P : PointedIrreducible ρ,
      (∃ y ∈ P.space, y ≠ 0 ∧ ∀ k ∈ finiteLevel U, ρ k y = y) →
      ∃ (s : ℂ) (x : P.space), s ≠ 0 ∧ ‖x‖ = 1 ∧ (x : E) ∈ B.block s) ∧
    ∀ {I : Type v} (P : I → PointedIrreducible ρ),
      Function.Injective (fun i => isotypicPart ρ hρ (P i).space) →
      ∀ s : I → ℂ, (∀ i, ∃ x : (P i).space, ‖x‖ = 1 ∧ (x : E) ∈ B.block (s i)) →
      let m := fun i => (Module.finrank ℂ (multiplicity hρ (P i)) : ℝ)
      (∀ i, FiniteDimensional ℂ (multiplicity hρ (P i))) ∧
      SpectralCounting (fun i => 1 + ‖s i‖) m B.C B.b ∧
      (∀ k : ℕ, B.b < k → Summable (fun i => m i / (1 + ‖s i‖)^k)) ∧
      ∀ {J : Type w} (source : J → I) (z : J → ℂ) (r : J → ℝ), (∀ j, 0 ≤ r j) →
        ∀ (M D : ℝ) (a : ℕ), 0 ≤ M → 1 ≤ D →
        (∀ i (t : Finset J), (∀ j ∈ t, source j = i) → ∑ j ∈ t, ‖z j‖ ≤ M * m i) →
        (∀ j, 1 + ‖s (source j)‖ ≤ D * (1 + r j)^a) →
        SpectralCounting (fun j => 1 + r j) (fun j => ‖z j‖) (M * B.C * D^B.b) (a * B.b) ∧
        ∀ k : ℕ, a * B.b < k → Summable (fun j => ‖z j‖ / (1 + r j)^k)

#check Statement

end Langlands.Stabilization.Local.MultiplicityCounting
