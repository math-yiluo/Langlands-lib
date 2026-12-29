import Langlands.Stabilization.Geometric.LeviSliceRegular
import Langlands.Stabilization.Geometric.OrbitalMeasureExpansion
import Langlands.Stabilization.Geometric.UnipotentHeckeEvaluation

/-! # Orbital bounds beyond the Hecke space -/

noncomputable section
open Langlands.Global
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u

namespace Langlands.Stabilization.Geometric
open GeometricTests
attribute [local instance] partTopology GlobalCentralTorus.domain_group

/-- Convergence on a pointwise dense test space gives an order zero
bound on each compact set modulo the center. The orbital integral then
acts on every regular component test and is invariant under conjugation. -/
def OrbitalRegularityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GlobalKGroup F} {Z : GlobalCentralTorus G}
    {V : Finset (Place F)} {ζ : Z.Character} {T : GeometricTests ζ V}
    {D : DistributionBasis ζ V T} {c : ζ.OrbitalClass V} {j : G.Indices V}
    {x : Z.domain V j} {m : OrbitalLift.QuotientMeasure x} {a : ℂˣ},
    D.OrbitalRatio c m a → T.ApproximatesSmooth →
    (∀ f : T.space, SmoothOnDomain Z V f.val ∧ CompactSupportMod Z V f.val) →
    (∀ K : Set (Z.domain V j), IsCompact K → ∃ B : ℝ, 0 ≤ B ∧
      ∀ b : Z.domain V j → ℂ, Continuous b →
        (∀ t y, b (⟨_,T.center_mem j t⟩ * y) = (ζ.onPlaces V t : ℂ)⁻¹ * b y) →
        (∀ y, b y ≠ 0 → ∃ z ∈ K, ∃ t, y = (⟨_,T.center_mem j t⟩ : Z.domain V j) * z) →
        m.Converges b ∧ ∀ r : ℝ, 0 ≤ r → (∀ y ∈ K, ‖b y‖ ≤ r) → ‖m.eval b‖ ≤ r * B) ∧
    (∀ b, T.RegularPart j b → m.Converges b ∧
      ∀ g : Z.domain V j, m.eval (fun y => b (g⁻¹ * y * g)) = m.eval b) ∧
    ∀ W : Submodule ℂ (Z.domain V j → ℂ), (∀ b ∈ W, T.RegularPart j b) →
      ∃ L : W →ₗ[ℂ] ℂ, ∀ b, L b = m.eval b.val

end Langlands.Stabilization.Geometric
