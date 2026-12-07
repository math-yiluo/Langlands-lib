import Langlands.Representation.NormalizedIntertwining.Archimedean.InducedDistributionQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformSurjective

/-!
# Parabolic induction of distributional quotients

Proof of the Library proposition `InducedDistributionQuotient`: over `ℝ` and over `ℂ`, if the
distribution transforms of the blocks of a shape map the `K`-finite principal series into and
onto the `K`-finite functions of blocks `π_i`, their Levi product transform maps the `K`-finite
Borel induction of the characters `g ↦ χ_{i,a}(det g)` into and onto `I(π, s)_K`, commuting
with the right derivatives. See the paired Markdown.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis BlockShape

variable {F : Type} [RCLike F]

/-- The character `g ↦ η(det g)` of `GL_n(F)` for a unital multiplicative `η : Fˣ → ℂ`. -/
def detCharacterHom (n : ℕ) (η : Fˣ → ℂ) (h1 : η 1 = 1)
    (hmul : ∀ x y, η (x * y) = η x * η y) : Langlands.GeneralLinear n F →* ℂˣ :=
  (MonoidHom.toHomUnits { toFun := η, map_one' := h1, map_mul' := hmul }).comp
    Matrix.GeneralLinearGroup.det

theorem detCharacterHom_apply (n : ℕ) (η : Fˣ → ℂ) (h1 : η 1 = 1)
    (hmul : ∀ x y, η (x * y) = η x * η y) (g : Langlands.GeneralLinear n F) :
    ((detCharacterHom n η h1 hmul g : ℂˣ) : ℂ) = η (Matrix.GeneralLinearGroup.det g) := rfl

/-- Parabolic induction of distributional quotients over a field `F` with the extension property
`KExtensionFor F`. -/
theorem inducedDistributionQuotientFor_of_kExtension (hKext : KExtensionFor F) :
    InducedDistributionQuotientFor F := by
  let : ∀ n : ℕ, MeasurableSpace (unitaryCompact F n) := fun _ => borel _
  have : ∀ n : ℕ, BorelSpace (unitaryCompact F n) := fun _ => ⟨rfl⟩
  intro N B π χ r D c ν πt hχ hν hD hT hsurj hspan s
  let χt : ∀ p : Fin (singletons N).length,
      Langlands.GeneralLinear ((singletons N).size p) F →* ℂˣ := fun p =>
    detCharacterHom _ (χ (B.indexEquiv.symm p).1 (B.indexEquiv.symm p).2) (hχ _ _).2.1
      (hχ _ _).2.2
  have hχmem : ∀ p, (fun x => (χt p x : ℂ)) ∈ (πt p).space := fun p => by
    rw [hspan p]
    exact Submodule.subset_span rfl
  have hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1 := by
    intro p v g
    have hv := v.2.1
    rw [hspan p] at hv
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hv
    rw [← ha]
    change a * χ _ _ (Matrix.GeneralLinearGroup.det g) =
      χ _ _ (Matrix.GeneralLinearGroup.det g) * (a * χ _ _ (Matrix.GeneralLinearGroup.det 1))
    rw [map_one, (hχ _ _).2.1]
    ring
  have hχχ : ∀ l (c : Fin (B.size l)) (x : Fˣ),
      (χt (B.index l c) (GeneralLinear.scalar x) : ℂ) = χ l c x := by
    intro l c x
    have hdet : Matrix.GeneralLinearGroup.det
        (GeneralLinear.scalar (n := 1) x : Langlands.GeneralLinear 1 F) = x :=
      Units.ext (by simp [GeneralLinear.scalar])
    change χ (B.indexEquiv.symm (B.index l c)).1 (B.indexEquiv.symm (B.index l c)).2
      (Matrix.GeneralLinearGroup.det (GeneralLinear.scalar (n := 1) x)) = χ l c x
    rw [hdet, show B.index l c = B.indexEquiv ⟨l, c⟩ from rfl, Equiv.symm_apply_apply]
  exact ⟨fun f hf =>
      leviDistributionTransform_mem_inducedKFinite D c ν χt χ hD hν hT hχt hχχ s hf,
    fun f hf =>
      exists_leviDistributionTransform_eq D c ν χt χ hKext hχ hD hν hT hsurj hχmem hχt hχχ s hf⟩

/-- Parabolic induction of distributional quotients over `ℝ` and over `ℂ`. -/
theorem inducedDistributionQuotient : InducedDistributionQuotient :=
  ⟨inducedDistributionQuotientFor_of_kExtension kExtension_real,
    inducedDistributionQuotientFor_of_kExtension kExtension_complex⟩

end Langlands.NormalizedIntertwining.Archimedean
