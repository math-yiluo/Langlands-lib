import Langlands.Automorphic.SupercuspidalComponent
import Langlands.Automorphic.HeckeTwist.FiniteLocalTwist
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Langlands.Global.Arithmetic.HarrisSetup

/-!
# Supercuspidal components stable under a twist, at a non-split conjugate pair

For a cuspidal realization `S` over a CM field `F`, a Hecke character `η` of `F`, a finite
place `v` of `F` and an extension `E/F`: `S` has a supercuspidal component at `v` isomorphic to
its twist by `η_v ∘ det` (`HasTwistStableSupercuspidalComponent`), and the pair `v`, `c(v)`
(complex conjugation) is non-split and twist-stable (`IsNonsplitTwistStablePair`): each of
`v` and `c(v)` has a single place of `E` above it and `S` has there a supercuspidal component
isomorphic to its twist by `η`. The lemma `not_isNonsplitTwistStablePair_iff` writes the
negation as the disjunction of its alternatives. See the paired Markdown.
-/

noncomputable section

universe uF uE uV

set_option autoImplicit false

namespace Langlands.Automorphic.CuspidalOperatorRealization

open Langlands.Global Langlands.Global.AdelicFunctoriality

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r : ℕ}

/-- `S` has at the finite place `v` a supercuspidal local component isomorphic to its twist by
the local character `η_v ∘ det`: some spectral presentation `P` of `S` has a supercuspidal
component `S_v = P.localComponent v`, and the realization of `S_v` multiplied by `η ∘ det`
(on which `GL_{r+1}(F_v)` acts by `η_v(det g) · S_v(g)`) has the same smooth class as
`S_v`. -/
def HasTwistStableSupercuspidalComponent (η : HeckeCharacter F)
    (S : CuspidalOperatorRealization F r) (v : FinitePlace F) : Prop :=
  ∃ P : CuspidalSpectralPresentation.{uF, uV} S,
    (P.localComponent v).IsSupercuspidal ∧
      ((P.localComponent v).heckeDeterminantTwist η).isoClass = (P.localComponent v).isoClass

/-- The non-split twist-stable case at a conjugate pair: each of `v` and its complex
conjugate `c(v)` has a single place of `E` above it, and `S` has at `v` and at `c(v)` a
supercuspidal component isomorphic to its twist by `η ∘ det`. -/
def IsNonsplitTwistStablePair [NumberField.IsCMField F] (E : Type uE) [Field E]
    [NumberField E] [Algebra F E] (η : HeckeCharacter F) (S : CuspidalOperatorRealization F r)
    (v : FinitePlace F) : Prop :=
  (∃ w₀ : FinitePlacesAbove E v, ∀ w, w = w₀) ∧
    S.HasTwistStableSupercuspidalComponent.{uF, uV} η v ∧
    (∃ wc : FinitePlacesAbove E (Harris.conjPlace F v), ∀ w, w = wc) ∧
    S.HasTwistStableSupercuspidalComponent.{uF, uV} η (Harris.conjPlace F v)

omit [NumberField F] [CompactSpace (AdeleQuotient F)] in
/-- A finite place of `F` has a single place of `E` above it exactly when it does not have two
distinct ones (some place of `E` lies above every finite place of `F`). -/
theorem exists_forall_eq_placesAbove_iff (E : Type uE) [Field E] [NumberField E] [Algebra F E]
    (v : FinitePlace F) :
    (∃ w₀ : FinitePlacesAbove E v, ∀ w, w = w₀) ↔
      ¬ ∃ w₁ w₂ : FinitePlacesAbove E v, w₁ ≠ w₂ := by
  constructor
  · rintro ⟨w₀, h⟩ ⟨w₁, w₂, hne⟩
    exact hne ((h w₁).trans (h w₂).symm)
  · intro h
    obtain ⟨w₀⟩ : Nonempty (FinitePlacesAbove E v) := inferInstance
    refine ⟨w₀, fun w => ?_⟩
    by_contra hw
    exact h ⟨w, w₀, hw⟩

/-- The negation of the non-split twist-stable case: `v` has two distinct places of `E` above
it, or `S` has no supercuspidal component at `v` isomorphic to its twist by `η`, or the same
holds at `c(v)`. -/
theorem not_isNonsplitTwistStablePair_iff [NumberField.IsCMField F] (E : Type uE) [Field E]
    [NumberField E] [Algebra F E] (η : HeckeCharacter F) (S : CuspidalOperatorRealization F r)
    (v : FinitePlace F) :
    ¬ S.IsNonsplitTwistStablePair.{uF, uE, uV} E η v ↔
      (∃ w₁ w₂ : FinitePlacesAbove E v, w₁ ≠ w₂) ∨
        ¬ S.HasTwistStableSupercuspidalComponent.{uF, uV} η v ∨
        (∃ w₁ w₂ : FinitePlacesAbove E (Harris.conjPlace F v), w₁ ≠ w₂) ∨
        ¬ S.HasTwistStableSupercuspidalComponent.{uF, uV} η (Harris.conjPlace F v) := by
  rw [IsNonsplitTwistStablePair, exists_forall_eq_placesAbove_iff,
    exists_forall_eq_placesAbove_iff]
  simp only [not_and_or, not_not]

end Langlands.Automorphic.CuspidalOperatorRealization
