import Langlands.Endoscopy.Weighted.RelativeIwasawa
import Langlands.Endoscopy.Weighted.RaoHeights

/-! # Positivity of ordinary heights from extremal lines -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Unramified
open GMFamily CentralProjection

universe t e d y w z

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
  {D : Type d} [Group D] [TopologicalSpace D]
  {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}

private local instance : NontriviallyNormedField F := LocalGalois.localNormedField F

/-- An extremal line of a parabolic, normalized on the compact orbit of its generator. -/
def IwasawaLine (A : IwasawaFamily D M ↥(parabolics R a))
    (π : (rationalCharacters M →+ ℝ) →ₗ[ℝ] a) (P : ↥(parabolics R a))
    (wt : a →ₗ[ℝ] ℝ) {κ : Type} [Fintype κ] (ρ : D →* Module.End F (κ → F)) (u : κ → F) : Prop :=
  (∀ k ∈ A.K, ‖ρ k u‖ = 1) ∧ ∃ χ : rationalCharacters M,
    (∀ h, wt (π h) = h χ) ∧ ∀ p : A.par P, ρ p.val u = (rationalCharacterEval χ (A.proj P p) : F) • u

/-- For each oriented wall, common lines of weight zero on its normal and
one further line separate the height space. The latter has a unit coordinate
fixed along the radical of the second chamber. -/
def SeparatingLines (A : IwasawaFamily D M ↥(parabolics R a))
    (π : (rationalCharacters M →+ ℝ) →ₗ[ℝ] a) : Prop :=
  ∀ (P Q : ↥(parabolics R a)) (v : a), IsAdjacentAlong R a P.val Q.val v →
    ∃ (wt : a →ₗ[ℝ] ℝ) (κ : Type) (_ : Fintype κ) (ρ : D →* Module.End F (κ → F)) (u : κ → F),
      IwasawaLine A π P wt ρ u ∧ 0 < wt v ∧
      (∃ i, ‖u i‖ = 1 ∧ ∀ n : A.par Q, A.proj Q n = 1 → ρ n.val u i = u i) ∧
      ∀ x : a, wt x = 0 →
        (∀ (ν : a →ₗ[ℝ] ℝ) {κ₀ : Type} [Fintype κ₀] (σ : D →* Module.End F (κ₀ → F)) (w : κ₀ → F),
          ν v = 0 → IwasawaLine A π P ν σ w → IwasawaLine A π Q ν σ w → ν x = 0) → x = 0

/-- Evaluate the line norm for the chosen field normalization. Separating
lines imply positivity, and give the height identities for a chart with
compatible radical, Levi and compact subgroup. -/
def OrdinaryPositivityStatement : Prop :=
  ∀ {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {M : GroupScheme (Spec (CommRingCat.of F))} [IsAffine M.X.left]
    {D : Type d} [Group D] [TopologicalSpace D] [IsTopologicalGroup D]
    {E : Type e} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : Finset E} {a : Submodule ℝ E} (A : IwasawaFamily D M ↥(parabolics R a))
    (π : (rationalCharacters M →+ ℝ) →ₗ[ℝ] a),
    (∀ s : ℝ, 0 < s → (∀ x : F, LocalField.residueNormalizedAbsoluteValue F x = ‖x‖ ^ s) →
      ∀ (P : ↥(parabolics R a)) (wt : a →ₗ[ℝ] ℝ) {κ : Type} [Fintype κ]
        (ρ : D →* Module.End F (κ → F)) (u : κ → F), IwasawaLine A π P wt ρ u →
        ∀ g, Real.exp (-wt (ordinaryHeight A π g P.val) / s) = ‖ρ g⁻¹ u‖) ∧
    (SeparatingLines A π → (∀ g, IsPositiveOrthogonalSet R a (-ordinaryHeight A π g)) ∧
      ∀ [MeasurableSpace D] {Y : Type y} [TopologicalSpace Y] {BD : TwistedSpace D Y}
        {N : Type w} [Group N] [TopologicalSpace N] [MeasurableSpace N]
        {Y₀ : Type z} [TopologicalSpace Y₀] {B₀ : TwistedSpace N Y₀}
        (J : ParabolicChart BD B₀) (P : ↥(parabolics R a)), J.K ≤ A.K.toSubgroup →
        (∀ l, J.i l ∈ A.incl.range) →
        (∀ n : J.U, ∃ p : A.par P, p.val = n.val ∧ A.proj P p = 1) →
        IwasawaHeights J R a P.val (ordinaryHeight A π))

end Langlands.Endoscopy.Weighted.Unramified
