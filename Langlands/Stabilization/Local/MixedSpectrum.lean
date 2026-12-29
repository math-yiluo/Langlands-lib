import Langlands.Stabilization.Local.MixedInversion
import Langlands.Stabilization.Local.MultiplicityCounting
import Langlands.Stabilization.Local.CutSpectrum

/-! # Counting and Fourier inversion in the mixed spectrum of X.7.3 -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5000000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical RealInnerProductSpace FourierTransform SchwartzMap ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Stabilization.Spectral
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open scoped Langlands.Endoscopy.SimultaneousTransfer.PointInstances

namespace Langlands.Stabilization.Local.MixedSpectrum

open AdelicInduction Weighted PadicTraceBound FiniteEpsilon FiniteTraceBound MixedTrace LeviPeak
open Langlands.Stabilization.Local.Spectral
attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField
  twistedPointTotallyDisconnected

universe u v

/-- Finiteness in bounded spectral regions and the weighted sum of X.7.3 (3). -/
def Counted {I : Type} (z : I → ℂ) (r : I → ℝ) : Prop :=
  (∀ i, 0 ≤ r i) ∧ (∀ B : ℝ, {i | r i ≤ B}.Finite) ∧
  ∃ k : ℕ, Summable (fun i => ‖z i‖ / (1 + r i)^k)

/-- Count the rows from a level spectrum, combine finitely many sources,
and pass from the mixed rows of the compact cuts to the selected traces. -/
def Statement : Prop :=
  (MultiplicityCounting.Statement.{v,0,0} →
    ∀ {F : Type} [Field F] [NumberField F] {N : GroupScheme (Spec (CommRingCat.of F))}
      [IsAffine N.X.left] [LocallyOfFiniteType N.X.hom] {d : ℕ}
      {hs : SmoothOfRelativeDimension d N.X.hom}
      {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      {ρ : Representation ℂ (AdelicGroupPoints F N) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
      (T : CountedDiscreteSpectrum hs ρ) (U : OpenSubgroup (FiniteAdelicGroupPoints F N))
      (hU : IsCompact (U : Set (FiniteAdelicGroupPoints F N)))
      {J : Type} (P : J → PointedIrreducible ρ),
      Function.Injective (fun j => isotypicPart ρ hρ (P j).space) →
      ∀ e : J → ℂ, (∀ j, ∃ x : (P j).space, ‖x‖ = 1 ∧ (x : E) ∈ (T.level U hU).block (e j)) →
      ∀ {I : Type} (source : I → J) (z : I → ℂ) (r : I → ℝ), (∀ i, 0 ≤ r i) →
        (∀ j, {i | source i = j}.Finite) →
        ∀ (c D : ℝ) (a : ℕ), 0 ≤ c → 1 ≤ D →
        (∀ j (t : Finset I), (∀ i ∈ t, source i = j) →
          ∑ i ∈ t, ‖z i‖ ≤ c * (Module.finrank ℂ (multiplicity hρ (P j)) : ℝ)) →
        (∀ i, 1 + ‖e (source i)‖ ≤ D * (1 + r i)^a) → Counted z r) ∧
  (∀ {J : Type} [Finite J] {I : J → Type} (z : (j : J) → I j → ℂ)
    (r : (j : J) → I j → ℝ), (∀ j, Counted (z j) (r j)) →
    Counted (fun i : Σ j, I j => z i.1 i.2) (fun i => r i.1 i.2)) ∧
  (PadicTraceBound.Statement.{u} → EpsilonBound.Statement.{u} → FiniteTraceBound.Statement.{u} →
    MixedTrace.Statement.{u} → MixedInversion.Statement.{u} → CutSpectrum.Statement →
    ∀ {F : Type} [Field F] [NumberField F]
      {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffine M.X.left]
      [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType M.X.hom] [IsAffineHom M.X.hom]
      {D : AdelicTwist F G} {H : AdelicTwist F M} {R : ProperLeviMap D H}
      {V : Finset (FinitePlace F)} (S : Family R V) (f : S.Test)
      (Ω : ∀ v, Set (Unitary.{u} (S.A v).levi.X)), Conditions f Ω →
      ∀ (L : AdelicDiscreteModel H) (K : AdelicLevels F M) (h : Cut L),
        (∀ X, ContDiff ℝ ∞ (h.b X)) →
      ∀ {I : Type} (π : I → Reps.{u} S), (∀ i v, π i v ∈ Ω v) →
      ∀ s : L.A → Parameters S,
        (∀ v x, ∃ y : L.A, ∀ p, phase x (s p v) = (𝐞 ⟪p, y⟫ : ℂ)) →
      ∀ (m : NumberField.InfinitePlace F → I → ℝ)
        (a b : NumberField.InfinitePlace F → I → 𝓢(L.A, ℂ)),
        (∀ v, Rapid (m v) (fun i => a v i)) → (∀ v, Rapid (m v) (fun i => b v i)) →
      ∀ (z : I → ℂ) (l : I → Labels H K V),
        let r := fun i => ∑ v, |m v i|
        let g := fun i p => z i * row f π s (fun v i => a v i) (fun v i => b v i) i p
        Counted z r → (∀ j, ∃ B, ∀ i, l i = j → r i ≤ B) →
        (∀ j : Labels H K V, ∀ X p,
          HasSum (fun i : {i // l i = j} => ∫ u, g i.val u * 𝓕 (h.b X) (p - u))
            (L.value K V j.1 j.2 (h.test X) p)) →
        (∀ i, Integrable (g i) ∧ Integrable (𝓕⁻ (g i))) ∧
        (∀ n : ℕ, Summable (fun i => ∫ p, (1 + ‖p‖)^n * ‖g i p‖)) ∧
        (∀ j : Labels H K V, Finite {i // l i = j} ∧ Integrable (height h j) ∧
          frequency h j = CutSpectrum.selected l g j) ∧
        Absolute h K V ∧
        (∀ X, HasSum (fun j : Labels H K V => height h j X) (∑' i, 𝓕⁻ (g i) X)) ∧
        (∀ p, HasSum (fun j : Labels H K V => frequency h j p) (∑' i, g i p)) ∧
        HasSum (fun j : Labels H K V => ∫ p, frequency h j p) (∑' i, ∫ p, g i p))

#check Counted
#check Statement

end Langlands.Stabilization.Local.MixedSpectrum
