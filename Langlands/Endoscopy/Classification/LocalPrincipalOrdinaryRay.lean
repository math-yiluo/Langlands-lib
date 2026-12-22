import Langlands.Endoscopy.Classification.LocalPrincipalBlockRay

/-! # Ordinary rays in matrix groups defined by fixed points -/

open Filter Topology
namespace Langlands.Endoscopy.Classification.PrincipalCuts.Descent
open GeneralLinear HarmonicAnalysis
universe u g b

/-- The image is contained in the fixed points and contains them near the
identity. The endomorphism preserves all three block groups individually. -/
structure FixedBlocks {F : Type u} [Field F] [TopologicalSpace F] {n : ℕ}
    {G : LocalGroup.{g}} {M : LocalGroup.{b}} (P : Descent G 1 M 1) (B : BlockShape n)
    (ρ : G.X →ₜ* GeneralLinear n F) (σ : GeneralLinear n F →* GeneralLinear n F) : Prop where
  embedding : IsClosedEmbedding ρ
  fixed : ∀ g, σ (ρ g) = ρ g
  near : ∀ᶠ x in 𝓝 (1 : GeneralLinear n F), σ x = x → x ∈ ρ.toMonoidHom.range
  lower : ∀ x ∈ B.oppositeUnipotentSubgroup F, σ x ∈ B.oppositeUnipotentSubgroup F
  diagonal : ∀ x ∈ B.leviSubgroup F, σ x ∈ B.leviSubgroup F
  upper : ∀ x ∈ B.unipotentSubgroup F, σ x ∈ B.unipotentSubgroup F
  levi : ∀ g, g ∈ P.chart.i.toMonoidHom.range ↔ ρ g ∈ B.leviSubgroup F
  radical : ∀ g, g ∈ P.chart.U ↔ ρ g ∈ B.unipotentSubgroup F

/-- For a strictly ordered block scalar in the image, the ordinary descent
has adapted levels, strict contraction and chambers on compact translates. -/
def OrdinaryRayStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : LocalGroup.{g}} {M : LocalGroup.{b}} (P : Descent G 1 M 1) {n : ℕ}
    (B : BlockShape n) (ρ : G.X →ₜ* GeneralLinear n F) (σ : GeneralLinear n F →* GeneralLinear n F),
    P.FixedBlocks B ρ σ →
    ∀ c : Fin B.length → Fˣ, B.blockScalar F c ∈ ρ.toMonoidHom.range →
    (∀ i j, i < j → ValuativeRel.valuation F (c i : F) < ValuativeRel.valuation F (c j : F)) →
    ∃ a : Subgroup.center M.X, ρ (P.chart.i a.val) = B.blockScalar F c ∧
    ∀ δ : M.X →* ℂ, {m | δ m = 1} ∈ 𝓝 (1 : M.X) →
    ∀ φ : SchwartzBruhat M.X, ∀ᶠ j : ℕ in atTop,
      ∃ C : Jacquet.DeepLevel P.chart.i.toMonoidHom P.chart.U δ a φ,
        (∀ g, g ∈ C.K ↔ ρ g ∈ rankPrincipalLevel F n j) ∧
        IsCompact (C.preimage : Set M.X) ∧
        (∀ S : Set M.X, IsCompact S → ∀ᶠ k : ℕ in atTop,
          ∀ h ∈ S, P.StrictAt C.K (a.val ^ k * h)) ∧
        ∀ S : Set M.X, IsCompact S → (∀ h, φ h ≠ 0 → h ∈ S) →
          ∀ᶠ k : ℕ in atTop,
            let T := (fun m => a.val ^ k * m) '' S
            P.OnRay C.K φ (a.val ^ k) T ∧
              ∀ m ∈ T, P.chart.du.IsMulRightInvariant ∧
                P.chart.Jacobian m (P.chart.root m ^ 2)⁻¹

end Langlands.Endoscopy.Classification.PrincipalCuts.Descent
