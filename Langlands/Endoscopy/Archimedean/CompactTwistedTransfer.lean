import Langlands.Endoscopy.Archimedean.CompactTypeProjectors
import Langlands.Endoscopy.Archimedean.TwistedTransferRows

/-! # Simultaneous compact type control from imaginary transfer identities -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean.CompactTransfer
open SpectralChamber PW.Levi PW.Levi.Characters InfinitesimalBlocks
open scoped Classical

universe u v w a b c d e r l n k p t g h m i j

/-- For a jointly transferable tuple, take a linear lift of the tuple, then
apply one of the common spectral projectors. The finite cut may be chosen
uniformly in the specified bounds on the auxiliary representatives. -/
def CompactTwistedTransferStatement : Prop :=
  ∀ {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} {θ : P.Aut} {ω : M →ₗ[ℝ] ℂ}
    [Finite (fixedWeyl P θ)] (δ : M →ₗ[ℝ] ℂ) {L : Type l}
    (B : L → InfinitesimalBlocks.{u,v,w,a,b,c,d} P θ ω)
    (j₀ : ∀ a, (B a).LocalType → SpectralType P θ), (∀ a, (B a).Labels δ (j₀ a)) →
    let C := family B j₀
    let R := data C
    let μ := types C
    ∀ {I : Type p} {D : Type t} [Finite I] [Finite D]
      (A : I → Tests.{i,j}) (Y : D → Target.{i,j})
      (T : ∀ z, Source A →ₗ[ℂ] (Y z).Stable)
      {W : Type g} [Group W] (ρ : W →* (Families R ≃L[ℂ] Families R))
      (Φ : Source A →ₗ[ℂ] Families R), (∀ σ, PreservesTypes R μ (ρ σ)) →
    LinearMap.range Φ = fixed R ρ → (spectrum R μ Φ).TypeComparison (HasTypes A) →
    ∀ {H : D → Type h} [∀ z, Group (H z)] {V : D → Type m} [∀ z, MulAction (H z) (V z)]
      (q : ∀ z, ParameterMap (H z) (fixedWeyl P θ) (V z) (FixedForm P θ))
      {L' : D → Type n} {J : ∀ z, L' z → Type k} (Q : ∀ z a, PW.Data (J z a))
      (ν : ∀ z a, J z a → Orbits (H z) (V z))
      (Ψ : ∀ z, (Y z).Stable →ₗ[ℂ] Families (Q z)),
      (∀ z, Function.Injective (Ψ z)) →
      (∀ z, (spectrum (Q z) (ν z) (Ψ z)).TypeComparison (Y z).Image) →
      (∀ z, ImaginaryRows.{u,v,w,a,b,c,d,e,r,l,_,n,k} B j₀ δ Φ (Q z)
        (fun a i => (q z).orbit (ν z a i)) ((Ψ z).comp (T z))) →
      Control A Y T ∧
      ∃ (π : TypeProjectors A (spectrum R μ Φ))
        (σ : LinearMap.range (LinearMap.pi T) →ₗ[ℂ] Source A),
        (∀ (s : Finset (SpectralType P θ)) f, Φ (π.apply s f) = project R μ ↑s (Φ f) ∧
          ∀ z, Ψ z (T z (π.apply s f)) =
            project (Q z) (ν z) ((q z).orbit ⁻¹' ↑s) (Ψ z (T z f))) ∧
        (∀ y, LinearMap.pi T (σ y) = y.val) ∧
        ∀ Ω : ∀ z, Finset (Y z).Types, ∃ s : Finset (SpectralType P θ), ∀ y : LinearMap.range (LinearMap.pi T),
          (∀ z, (Y z).Image (Ω z) (y.val z)) →
            HasTypes A (s.biUnion π.bound) (π.apply s (σ y)) ∧
            LinearMap.pi T (π.apply s (σ y)) = y.val

end Langlands.Endoscopy.Archimedean.CompactTransfer
