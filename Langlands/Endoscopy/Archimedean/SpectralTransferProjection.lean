import Langlands.Endoscopy.Archimedean.EllipticCenterTransfer
import Langlands.Endoscopy.Archimedean.SpectralSum

/-! # Spectral projections on the image of transfer -/

namespace Langlands.Endoscopy.Archimedean
open SpectralChamber PW.Levi PW.Levi.Characters InfinitesimalBlocks

universe u v w a b c d e r l g h m n k

/-- Transfer commutes with spectral cuts. Finite source support gives finite
target support. Conversely a family in the image supported on finitely many
auxiliary types has a preimage supported on their ambient types. -/
def SpectralTransferProjectionStatement : Prop :=
  ∀ {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} {θ : P.Aut} {ω : M →ₗ[ℝ] ℂ}
    [Finite (fixedWeyl P θ)] (δ : M →ₗ[ℝ] ℂ) {L : Type l}
    (B : L → InfinitesimalBlocks.{u,v,w,a,b,c,d} P θ ω)
    (j : ∀ a, (B a).LocalType → SpectralType P θ), (∀ a, (B a).Labels δ (j a)) →
    let C := family B j
    let R := data C
    let μ := types C
    ∀ {W : Type g} [Group W] (ρ : W →* (Families R ≃L[ℂ] Families R)),
    (∀ σ, PreservesTypes R μ (ρ σ)) →
    ∀ {H : Type h} [Group H] {V : Type m} [MulAction H V]
      (q : ParameterMap H (fixedWeyl P θ) V (FixedForm P θ))
      {L' : Type n} {I : L' → Type k} (Q : ∀ a, PW.Data (I a))
      (ν : ∀ a, I a → Orbits H V) (T : fixed R ρ →ₗ[ℂ] Families Q),
    (∀ y, (fun f => values Q (T f) y) ∈
      transferSpan.{u,v,w,a,b,c,d,e,r,l,_} B j δ (fixed R ρ).subtype (q.orbit (label Q ν y))) →
    (∀ s : Set (SpectralType P θ), ∃ p : fixed R ρ →L[ℂ] fixed R ρ, ∀ f,
      (p f).val = project R μ s f.val ∧ T (p f) = project Q ν (q.orbit ⁻¹' s) (T f)) ∧
    (∀ s : Set (SpectralType P θ), s.Finite → (q.orbit ⁻¹' s).Finite ∧
      ∀ f : fixed R ρ, SupportedBy R μ s f.val → SupportedBy Q ν (q.orbit ⁻¹' s) (T f)) ∧
    (∀ s : Set (Orbits H V), s.Finite → (q.orbit '' s).Finite ∧
      ∀ g ∈ LinearMap.range T, SupportedBy Q ν s g →
        ∃ f : fixed R ρ, SupportedBy R μ (q.orbit '' s) f.val ∧ T f = g)

end Langlands.Endoscopy.Archimedean
