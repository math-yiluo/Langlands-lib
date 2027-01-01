import Langlands.Endoscopy.Archimedean.SpectralCharacterLabels
import Langlands.Algebra.LieEnvelopingEquiv

/-! # Conjugacy of infinitesimal characters across Levi blocks -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean
open Langlands.RealReductive Langlands.Algebra.LieEnvelopingEquiv SpectralChamber

universe u v w a b c d e r s t

/-- A nonzero matrix entry for transport of elliptic distributions. The Lie
algebra isomorphism respects the cocharacters up to an ambient Weyl element,
and the distribution map intertwines the induced action of the centers. -/
def InfinitesimalBlocks.ConjugateEntry
    {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} {θ : P.Aut} {ω : M →ₗ[ℝ] ℂ}
    (B : InfinitesimalBlocks.{u,v,w,a,b,c,d} P θ ω)
    (D : InfinitesimalBlocks.{u,v,w,e,r,s,t} P θ ω) (i : B.Index) (k : D.Index) : Prop :=
  ∃ (F : B.L ≃ₗ⁅ℂ⁆ D.L) (g : P.weylGroup) (S : B.Dist →ₗ[ℂ] D.Dist),
    (∀ m, F (B.cartan.cochar m).val = (D.cartan.cochar (g • m)).val) ∧
    (∀ Z x, S (B.act Z x) = D.act (center (enveloping F) Z) (S x)) ∧
    D.coord.basis.repr (S (B.coord.basis i)) k ≠ 0

/-- Pullback of the Harish-Chandra parameter between distinct realizations
and equality of ambient labels at each nonzero matrix entry. -/
def LeviCharacterConjugationStatement : Prop :=
  (∀ {L : Type a} [LieRing L] [LieAlgebra ℂ L] {L' : Type e} [LieRing L'] [LieAlgebra ℂ L']
    {H : LieSubalgebra ℂ L} {K : LieSubalgebra ℂ L'} (F : L ≃ₗ⁅ℂ⁆ L') (T : H ≃ₗ[ℂ] K),
    (∀ x : H, F x.val = (T x).val) → ∀ Λ χ, IsHarishChandraParameter K Λ χ →
      IsHarishChandraParameter H (Λ.comp T.toLinearMap)
        (χ.comp (center (enveloping F)).toAlgHom)) ∧
  ∀ {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] {P : RootPairing ι ℝ M N} {θ : P.Aut} {ω : M →ₗ[ℝ] ℂ}
    (B : InfinitesimalBlocks.{u,v,w,a,b,c,d} P θ ω)
    (D : InfinitesimalBlocks.{u,v,w,e,r,s,t} P θ ω) (δ : M →ₗ[ℝ] ℂ)
    (j : B.LocalType → SpectralType P θ) (j' : D.LocalType → SpectralType P θ),
    B.Labels δ j → D.Labels δ j' → ∀ i k, B.ConjugateEntry D i k →
      j' (D.coord.label k) = j (B.coord.label i)

end Langlands.Endoscopy.Archimedean
