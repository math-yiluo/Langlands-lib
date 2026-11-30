import Langlands.Geometry.Building.KPMoyPrasadIsomorphismStatement
import Langlands.Geometry.Building.KPWeaklyInducedTorus
import Langlands.Geometry.Building.TorusFiltration.Lie
import Langlands.Geometry.Building.TorusFiltration.Points
import Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension

/-! # The Moy–Prasad isomorphism for tori over the base field

For a torus `S` over a nonarchimedean local field `F` with maximal unramified extension `K`,
the minimal congruent filtration `S(F)_r = minimalCongruentBasePoints` is the inverse image of
the filtration `T(K)_r` of `T = S_K` under `S(F) → T(K)`. This module defines the Lie
filtration `𝔰_r = minimalCongruentBaseLie` in the same way, as the inverse image of `𝔱(K)_r`
under base change `Lie(S) → Lie(S_K)`, and states the Moy–Prasad isomorphism
`S(F)_r / S(F)_s ≅ 𝔰_r / 𝔰_s` under the three alternatives of KP §13.5, the torus case of
KP Theorem 13.5.1 (1) (Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach*, 2023,
printed p. 474).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal ValuativeRel

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left]
    [IsAffine (torusUnramifiedBaseChange F S).X.left]

/-- Base change of generic Lie algebras `Lie(S) → Lie(S_K)` from `F` to its maximal
unramified extension `K`, with values in the generic Lie algebra of
`torusUnramifiedBaseChange F S`. -/
def torusBaseChangeLie :
    GenericLie 𝒪[F] S.toGrp →+
      GenericLie (fixedFieldIntegers F) (torusUnramifiedBaseChange F S).toGrp :=
  GenericLie.baseChangeMap 𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) S.toGrp

theorem torusBaseChangeLie_apply (X : GenericLie 𝒪[F] S.toGrp) :
    torusBaseChangeLie F S X =
      GenericLie.baseChangeMap 𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) S.toGrp X :=
  rfl

variable (hS : IsTorus S.toGrp)

/-- The Lie filtration `𝔰_r` of an `F`-torus `S`: the vectors of `Lie(S)` whose base change
lies in the minimal congruent Lie filtration `𝔱(K)_r` of `S_K`. -/
def minimalCongruentBaseLie (r : ℝ≥0) : AddSubgroup (GenericLie 𝒪[F] S.toGrp) :=
  (minimalCongruentLie F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS)
    r).toAddSubgroup.comap (torusBaseChangeLie F S)

theorem mem_minimalCongruentBaseLie (r : ℝ≥0) (X : GenericLie 𝒪[F] S.toGrp) :
    X ∈ minimalCongruentBaseLie F S hS r ↔
      torusBaseChangeLie F S X ∈
        minimalCongruentLie F (torusUnramifiedBaseChange F S) (IsTorus.baseChange hS) r :=
  Iff.rfl

end Langlands.Geometry.Building

namespace Langlands.Geometry.Building

/-- **KP Theorem 13.5.1 (1) for tori.** Let `S` be a torus over a nonarchimedean local field
`F` and `0 < r ≤ s`. Assume one of the three alternatives of KP §13.5 for `S`:
(1) the base change `S_K` to the maximal unramified extension is weakly induced and `s ≤ 2r`;
(2) `r = r₀ + n` with `0 ≤ r₀ < 1` and `n` a positive integer, and `s ≤ r₀ + 2n`;
(3) `s ≤ 2r ≤ r + 1`.
Then `S(F)_r / S(F)_s ≅ 𝔰_r / 𝔰_s` as abstract groups, for the minimal congruent filtration
`S(F)_r` and the Lie filtration `𝔰_r = minimalCongruentBaseLie`. -/
def MinimalCongruentBaseMoyPrasadStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left]
    [IsAffine (torusUnramifiedBaseChange F S).X.left] (hS : IsTorus S.toGrp) (r s : ℝ≥0),
    0 < r → r ≤ s →
    ((IsWeaklyInducedTorus F (torusUnramifiedBaseChange F S) ∧ s ≤ 2 * r) ∨
      (∃ (r₀ : ℝ≥0) (n : ℕ), r₀ < 1 ∧ 0 < n ∧ r = r₀ + n ∧ s ≤ r₀ + 2 * n) ∨
      (s ≤ 2 * r ∧ 2 * r ≤ r + 1)) →
      HasMoyPrasadQuotientIso
        (minimalCongruentBasePoints F S (IsTorus.baseChange hS) r)
        (minimalCongruentBasePoints F S (IsTorus.baseChange hS) s)
        (minimalCongruentBaseLie F S hS r) (minimalCongruentBaseLie F S hS s)

end Langlands.Geometry.Building
