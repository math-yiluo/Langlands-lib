import Langlands.Endoscopy.Classification.LocalPrincipalIncidence
import Langlands.Group.GL.BlockRay

/-! # Parabolic descent in block coordinates -/

open Filter Topology
namespace Langlands.Endoscopy.Classification.PrincipalCuts.Descent
open GeneralLinear HarmonicAnalysis
universe u g b

/-- Realization of the Levi, radicals and levels in block coordinates.
The factorization condition is only imposed on levels from depth `d` onward. -/
structure BlockLevels {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}
    (P : Descent G θ M τ) {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    {n : ℕ} (B : BlockShape n) (ρ : G.X →ₜ* GeneralLinear n F) (K : OpenSubgroup G.X)
    (d : ℕ) : Prop where
  embedding : IsEmbedding ρ
  levi : ∀ g, g ∈ P.chart.i.toMonoidHom.range ↔ ρ g ∈ B.leviSubgroup F
  upper : ∀ g, g ∈ P.chart.U ↔ ρ g ∈ B.unipotentSubgroup F
  stable_upper : ∀ g, θ g ∈ P.chart.U ↔ g ∈ P.chart.U
  stable_lower : ∀ g, ρ (θ g) ∈ B.oppositeUnipotentSubgroup F ↔ ρ g ∈ B.oppositeUnipotentSubgroup F
  initial : ∀ g, g ∈ K ↔ ρ g ∈ rankPrincipalLevel F n d
  stable : ∀ j ≥ d, ∀ g, ρ (θ g) ∈ rankPrincipalLevel F n j ↔ ρ g ∈ rankPrincipalLevel F n j
  factor : ∀ j ≥ d, ∀ g, ρ g ∈ rankPrincipalLevel F n j →
    ∃ l m u, ρ l ∈ rankPrincipalLevel F n j ∧ ρ l ∈ B.oppositeUnipotentSubgroup F ∧
      ρ m ∈ rankPrincipalLevel F n j ∧ ρ m ∈ B.leviSubgroup F ∧
      ρ u ∈ rankPrincipalLevel F n j ∧ ρ u ∈ B.unipotentSubgroup F ∧ g = l * m * u

/-- A compact set covering the test cosets gives chambers, strict levels and
the normalized radical Jacobian after sufficiently deep central translation. -/
def BlockChamberStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}
    (P : Descent G θ M τ) {n : ℕ} (B : BlockShape n) (ρ : G.X →ₜ* GeneralLinear n F)
    (K : OpenSubgroup G.X) (d : ℕ), P.BlockLevels B ρ K d → IsCompact (K : Set G.X) →
    Function.Involutive θ → ∀ (π : Fˣ), Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) π →
    ∀ (z : ℕ → Subgroup.center M.X) (a : ℕ → Fin B.length → Fˣ),
      (∀ k, θ (P.chart.i (z k).val) = P.chart.i (z k).val) →
      (∀ k, ρ (P.chart.i (z k).val) = B.blockScalar F (a k)) →
      (∀ i j, i < j → Tendsto (fun k => ((a k i * (a k j)⁻¹ : Fˣ) : F)) atTop (𝓝 0)) →
      ∀ (φ : SchwartzBruhat M.X) (S : Set M.X), IsCompact S →
        (∀ h, φ h ≠ 0 → ∀ m, m * h⁻¹ ∈ P.level K → m ∈ S) →
        ∀ᶠ k in atTop,
          let C := (fun m => (z k).val * m) '' S
          P.OnRay K φ (z k).val C ∧
            ∀ m ∈ C, P.chart.du.IsMulRightInvariant ∧
              P.chart.Jacobian m (P.chart.root m ^ 2)⁻¹

end Langlands.Endoscopy.Classification.PrincipalCuts.Descent
