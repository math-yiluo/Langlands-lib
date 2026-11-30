import Langlands.TraceFormula.GeneralLinearCuspidalTestSpectralExpansionStatement
import Langlands.Representation.Whittaker.GeneralLinear

/-!
# Local genericity of the summands of the canonical cuspidal `L²([GL_n])`

Let `E` be a number field, `G = GL_{r+1}` over `E` and `L²([G])` the canonical space of
square-integrable functions on `[G] = A_G G(E) \ G(𝔸_E)`. The statement
`GeneralLinearCanonicalCuspidalLocalGenericityStatement` asserts the following. Let `P` be an
irreducible closed invariant subspace of the cuspidal subspace of `L²([G])`, and let `ρ` be an
irreducible admissible representation of `GL_{r+1}(E_p)`, at a finite place `p`, that embeds
equivariantly in `P`. Then `ρ` is generic for every nontrivial unitary additive character of
`E_p`.

This is the local form of the global genericity of cuspidal automorphic representations of
`GL_n` (the Whittaker expansion of cusp forms; Shalika 1974, Theorem 5.9;
Getz–Hahn 2024, Theorem 11.3.6). The module contains no proof. See
`GeneralLinearCanonicalCuspidalLocalGenericityStatement.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.HarmonicAnalysis

namespace Langlands.Automorphic

local instance canonicalCuspidalGenericityIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance canonicalCuspidalGenericitySmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

set_option hygiene false in
/-- The `GL_{r+1}` group scheme over `E`, for the bound variables `E` and `r`. -/
local notation "GLᵣ" => GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of E)

/-- **Local genericity of the summands of the canonical cuspidal `L²([GL_{r+1}])`.**

Let `E` be a number field, `r : ℕ`, `G = GL_{r+1}` over `E` and `R` the right regular
representation of `G(𝔸_E)` on the canonical `L²([G])` (`canonicalL2RightAction`). Let `P` be an
irreducible closed invariant subspace of `L²([G])` (`IsIrreducibleSubrepresentation`) contained
in the cuspidal subspace `canonicalFullAEL2CuspidalSubmodule`. Let `p` be a finite place of `E`
and `ρ` an irreducible admissible representation of `GL_{r+1}(E_p)` on a complex vector space
`V`. Suppose that there is a nonzero linear map `j : V → L²([G])` with range in `P` such that
`j (ρ g x) = R (ι_p g) (j x)` for all `g` and `x`, where `ι_p` inserts a matrix at the place `p`
(`ofPlace` composed with the inverse of `localGLEquiv`). Then `ρ` is generic
(`Whittaker.IsGeneric`) for every nontrivial unitary additive character `ψ` of `E_p`. -/
def GeneralLinearCanonicalCuspidalLocalGenericityStatement : Prop :=
  ∀ (E : Type) [Field E] [NumberField E] (r : ℕ) (hG : IsConnectedReductive GLᵣ),
    let R := RestrictionSplitCentre.canonicalL2RightAction E GLᵣ centralSplitTorusCharacter hG
    ∀ P : Submodule ℂ (Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLᵣ)),
      Langlands.Analysis.IsIrreducibleSubrepresentation R P →
      P ≤ RestrictionSplitCentre.canonicalFullAEL2CuspidalSubmodule E GLᵣ
        centralSplitTorusCharacter parabolicDynamic hG →
      ∀ (p : Langlands.Global.FinitePlace E) (V : Type) [AddCommGroup V] [Module ℂ V]
        (ρ : Representation ℂ (GeneralLinear (r + 1) (FiniteCompletion E p)) V),
        ρ.IsIrreducible → IsAdmissible ρ →
        ∀ j : V →ₗ[ℂ] Lp ℂ 2 (RestrictionSplitCentre.canonicalMeasure E GLᵣ), j ≠ 0 →
          LinearMap.range j ≤ P →
          (∀ g x, j (ρ g x) =
            R (ofPlace E GLᵣ (.inr p)
              ((Langlands.TraceFormula.localGLEquiv E (r + 1) (.inr p)).symm g)) (j x)) →
          ∀ ψ : UnitaryAdditiveCharacter (FiniteCompletion E p), Whittaker.IsGeneric ψ r ρ

end Langlands.Automorphic
