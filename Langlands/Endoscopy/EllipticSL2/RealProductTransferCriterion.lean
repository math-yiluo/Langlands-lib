import Langlands.Endoscopy.EllipticSL2.RealProductFiniteComparison

/-! # Detecting singular matching on the graph of transfer -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
open Cone
attribute [local instance high] torusTopology
set_option autoImplicit false

section Graph

variable {F G Y R : Type*} (E : (F ⊕ G) × Y → R → ℂ) (D : (F ⊕ G) × Y → ℂ)

/-- Singular values agree whenever all regular rows agree. The two finite tests may differ. -/
def MatchesSingular : Prop :=
  ∀ f g y y', E (.inl f, y) = E (.inr g, y') → D (.inl f, y) = D (.inr g, y')

/-- A fixed transfer suffices if the target functional can be interpolated on its own. -/
theorem interpolation_iff_graph (T : F → G)
    (hT : ∀ f y, E (.inl f, y) = E (.inr (T f), y))
    (hD : Interpolates (fun x : G × Y => E (.inr x.1, x.2)) (fun x => D (.inr x.1, x.2))) :
    Interpolates E D ↔ ∀ f y, D (.inl f, y) = D (.inr (T f), y) := by
  refine ⟨fun h f y => h.eq (hT f y), fun h => ?_⟩
  have hi := hD.precomp (fun x : (F ⊕ G) × Y => (Sum.elim T id x.1, x.2))
  convert hi using 1
  · funext x
    rcases x with ⟨f | g, y⟩
    · exact hT f y
    · rfl
  · funext x
    rcases x with ⟨f | g, y⟩
    · exact h f y
    · rfl

theorem interpolation_iff_matchesSingular (T : F → G)
    (hT : ∀ f y, E (.inl f, y) = E (.inr (T f), y))
    (hD : Interpolates (fun x : G × Y => E (.inr x.1, x.2)) (fun x => D (.inr x.1, x.2))) :
    Interpolates E D ↔ MatchesSingular E D :=
  ⟨fun h _ _ _ _ he => h.eq he, fun h =>
    (interpolation_iff_graph E D T hT hD).mpr fun f y => h f (T f) y y (hT f y)⟩

end Graph

variable {K : Type} [Field K] [NumberField K] {I H Y : Type*} (r : I ↪ RealPlace K)
  {S : Finset (FinitePlace K)} {d : K} {W : Set (Coordinates S)}
  [Fintype I] [Nonempty I] [Fintype H] [Fact (¬ IsSquare d)]
  [∀ i, Fact (¬ IsSquare (radicands r d i))] (hW : IsOpen W)
  (E : Y → Row d W → ℂ) (hE : FiniteContinuous E)
  {G P : I → Type} (D : ∀ i, Presentation (radicands r d i) (G i) (P i))
  (σ : globalSamples r S d W → ∀ i, P i)
  (hσ : ∀ v, project D (σ v) = v.val) (b : H → ∀ i, P i)
  (Q : Row d W → ℂˣ)

include hW hE hσ in
/-- Interpolate target sums directly, allowing arbitrary repeated lifts and projections. -/
theorem interpolate_read (c : H → Y → ℂ) (hc : ∀ k, Interpolates E (c k)) :
    Interpolates (fun x : (∀ i, G i) × Y => fun v =>
      E x.2 v * (Q v : ℂ) * read D x.1 (σ (index r v)))
      (fun x => ∑ k, c k x.2 * read D x.1 (b k)) := by
  let e := Equiv.prodCongr (transport D) (Equiv.refl Y)
  rw [← interpolates_equiv_iff e]
  have he : (fun x : (∀ i, G i) × Y => fun v =>
      E x.2 v * (Q v : ℂ) * read D x.1 (σ (index r v))) ∘ e =
      fun x v => products r E id x v * ((Q v * weight D (σ (index r v)) : ℂˣ) : ℂ) := by
    funext x v
    change E x.2 v * (Q v : ℂ) * read D (transport D x.1) (σ (index r v)) = _
    rw [read_transport, hσ, Units.val_mul, mul_mul_mul_comm]
    rfl
  rw [he, interpolates_mul_units_iff]
  apply Interpolates.sum (b := fun k (x : Tests (radicands r d) × Y) =>
    c k x.2 * read D (transport D x.1) (b k))
  intro k
  have h := (factor_unit_iff E (c k) (weight D (b k))).mpr (hc k)
  have hi := interpolate_factor r hW E hE id (project D (b k)) h
  convert hi using 1
  funext x
  rw [read_transport, mul_comm (ev _ _), ← mul_assoc]
  rfl

include hW hσ in
theorem interpolate_read_finite (c : H → LocalRow d W →₀ ℂ) :
    Interpolates (fun x : (∀ i, G i) × SchwartzBruhat (Coordinates S) => fun v =>
      scaledSample Q x.2 v * read D x.1 (σ (index r v)))
      (fun x => ∑ k, finiteDistribution (c k) x.2 * read D x.1 (b k)) :=
  interpolate_read r hW _ (sample_continuous _ finiteTest_continuous) D σ hσ b Q
    (fun k => finiteDistribution (c k)) (fun k => interpolate_finiteDistribution hW (c k))

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
