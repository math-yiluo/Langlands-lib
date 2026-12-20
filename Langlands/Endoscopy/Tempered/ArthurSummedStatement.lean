import Langlands.Endoscopy.Tempered.ComponentLocalization
import Langlands.Endoscopy.Tempered.SupplementaryVanishing

/-! # The restricted summed comparison of Arthur §6.4

Arthur, *The endoscopic classification of representations: orthogonal and symplectic
groups*, §6.4, attaches to a local generic parameter `φ` in one of three critical
cases a global pair `(Ġ, φ̇)` and uses the identity (6.4.2)

`∑_x (ḟ'_Ġ(φ̇, ẋ) − ḟ_Ġ(φ̇, ẋ)) = 0`.

This file records the global inputs from which (6.4.2) is derived, case by case:

* the elliptic case (6.4.1) = (5.2.4) with `r > 1`: the identity of Lemma 5.2.1,
  (5.2.7) = (5.2.8), together with the inputs of the proof of Lemma 5.4.3 at a place
  `v` satisfying (5.4.1)(c): the factorization (4.2.4)–(4.2.5), the expansions
  (5.4.8)–(5.4.9) in the basis `T(G_v)`, and Corollary 3.5.3;
* the elliptic case with `q = r = 1`, display (5.2.10): the identity of Lemma 5.2.2,
  (5.2.11) + (5.2.12) = (5.2.13), with the companion datum `G^∨` whose term (5.2.12)
  is one more nonnegative piece of the spectral side, and the same inputs at `v` as
  in the proof of Lemma 5.4.4;
* the exceptional families (4.5.11) and (4.5.12): the expansion (4.5.13) and the
  vanishing at the end of the proof of Proposition 4.5.1, which give (4.5.16) over
  all of `𝒮_ψ` (Corollary 4.5.2).

The proposition `ArthurSummedStatement` asserts that in each case
`ComponentTerms.SummedOn` holds on the actual component set (the elliptic set, or
all components): the signed sum vanishes, for generic parameters it takes the form
(6.4.2) with the endoscopic term first, and every restricted comparison localized at
that component set satisfies `RestrictedComparison.Summed`. -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
namespace ArthurSummed

/-- A global pair `(G, ψ)`, `ψ ∈ F̃²_ell(G)` generic, of the shape (5.2.4),
`ψ = 2ψ₁ ⊞ ⋯ ⊞ 2ψ_q ⊞ ψ_{q+1} ⊞ ⋯ ⊞ ψ_r` with
`𝒮_ψ = (O(2, ℂ)^q × O(1, ℂ)^{r-q})^+_ψ`, `q ≥ 1`, in the case `r > 1`, together with the
identity of Arthur's Lemma 5.2.1 and the inputs of the proof of Lemma 5.4.3 at a
place `v` satisfying (5.4.1)(c). The spectral side `L` has one piece
`ι̃(N, G*) tr R*_disc,ψ(f*)` for each `G* ∈ Ẽ_sim(N)`. -/
structure EllipticPair.{uS, uH, uM, uJ, uV, uW, uB, uR, uQ} where
  /-- The component-indexed terms of `(G, ψ)`. -/
  C : ComponentTerms.{uS, uH}
  /-- The parameter is generic: `s_ψ = 1` and `ε^G_ψ = 1`. -/
  generic : C.Generic
  /-- The number `q` of doubled simple constituents. -/
  q : ℕ
  /-- The number `r` of distinct simple constituents. -/
  r : ℕ
  one_le_q : 1 ≤ q
  q_le_r : q ≤ r
  /-- The degree restriction of Lemma 5.2.1. -/
  one_lt_r : 1 < r
  /-- The spectral side (5.2.7) on compatible families `{f*}`: its pieces are the
  terms `ι̃(N, G*) tr R*_disc,ψ(f*)`, `G* ∈ Ẽ_sim(N)`. -/
  L : SpectralSide.{uS, uH, uM, uJ} C
  /-- Every `f ∈ H̃(G)` is the function `f*` at `G* = G` of a compatible family. -/
  embeds : L.Embeds
  /-- The positive constant `c = c(G, ψ)` of Lemma 5.2.1. -/
  c : ℝ
  c_pos : 0 < c
  /-- Lemma 5.2.1: (5.2.7) equals (5.2.8),
  `c ∑_{x ∈ 𝒮_ψ,ell} ε^G_ψ(x) (f'_G(ψ, s_ψ x) − f_G(ψ, x))`. -/
  lhs_eq : ∀ F, L.lhs F = (c : ℂ) * C.signedSum C.ell (L.member F)
  /-- The local data at the place `v`. -/
  place : PlaceExpansion.{uS, uH, uV, uW, uB, uR, uQ} C
  /-- (4.2.4)–(4.2.5): the component terms of `f = f_v f^v` factorize. -/
  factorizes : place.Factorizes
  /-- (5.4.8)–(5.4.9): the expansions in the basis `T(G_v)`. -/
  expands : place.Expands
  /-- A triple `(M_v, π_v, r)` represents a class of the form `(M_v, σ_v, 1)` only
  if `r = 1`. -/
  trivialOnlyAtOne : place.TrivialOnlyAtOne
  /-- (5.4.1)(c): every `x ∈ 𝒮_ψ,ell` has nontrivial image `r_v(x)` in `R_{ψ_v}`. -/
  regular : place.Regular C.ell
  /-- Corollary 3.5.3 at the place `v` for the spectral side `L`. -/
  vanishing : L.SupplementaryVanishing place

/-- A generic global pair `(G, ψ)` with `ψ = 2ψ₁` and `𝒮_ψ = O(2, ℂ)`, the case
`q = r = 1` of (5.2.4) displayed in (5.2.10), together with the second datum
`G^∨ ∈ Ẽ_sim(N)`, for which `S^∨_ψ = Sp(2, ℂ)`, the identity of Arthur's Lemma 5.2.2
and the inputs of the proof of Lemma 5.4.4 at a place `v` satisfying (5.4.1)(c). The
elliptic set `𝒮_ψ,ell` is a single component `x₁`; the component group of
`(G^∨, ψ)` is trivial, with its single element `x₁^∨`. The spectral side `L` has the
pieces `ι̃(N, G*) tr R*_disc,ψ(f*)` of (5.2.11) and one further piece `companion`,
the term (5.2.12), which equals (5.4.11) and is a nonnegative combination of
irreducible characters. -/
structure DoubledPair.{uS, uH, uS', uH', uM, uJ, uV, uW, uB, uR, uQ} where
  /-- The component-indexed terms of `(G, ψ)`. -/
  C : ComponentTerms.{uS, uH}
  /-- The parameter is generic: `s_ψ = 1` and `ε^G_ψ = 1`. -/
  generic : C.Generic
  /-- The unique elliptic component `x₁`. -/
  x₁ : C.S
  ell_eq : C.ell = {x₁}
  /-- The component-indexed terms of the companion pair `(G^∨, ψ)`. -/
  Cv : ComponentTerms.{uS', uH'}
  /-- The unique component `x₁` of `(G^∨, ψ)`. -/
  x₁v : Cv.S
  univ_eq : (Finset.univ : Finset Cv.S) = {x₁v}
  /-- The linear form `f^∨ ↦ (f^∨)^M(ψ₁)` for the Levi subgroup `M ≅ GL(N/2)`. -/
  levi : Cv.H → ℂ
  /-- The stable linear form of `(G^∨, ψ)` at its component: `f'_{G^∨}(ψ, x₁) =
  (f^∨)^M(ψ₁)`, from the definitions (4.2.5)' and (2.2.6). -/
  endo_eq_levi : ∀ g, Cv.endo x₁v g = levi g
  /-- The spectral side (5.2.11) + (5.2.12) on compatible families `{f*}`. -/
  L : SpectralSide.{uS, uH, uM, uJ} C
  /-- Every `f ∈ H̃(G)` is the function `f*` at `G* = G` of a compatible family. -/
  embeds : L.Embeds
  /-- The function `f^∨ = f*` at `G* = G^∨` of a compatible family. -/
  memberV : L.Fam → Cv.H
  /-- Every `f^∨ ∈ H̃(G^∨)` occurs in a compatible family. -/
  memberV_surjective : Function.Surjective memberV
  /-- The index of the piece (5.2.12). -/
  companion : L.J
  /-- The piece (5.2.12): `(1/8) ((f^∨)^M(ψ₁) − f^∨_{G^∨}(ψ, x₁))`. -/
  companion_eq : ∀ F, L.piece companion F =
    (1 / 8 : ℂ) * (levi (memberV F) - Cv.op x₁v (memberV F))
  /-- Lemma 5.2.2: the sum of (5.2.11) and (5.2.12) equals (5.2.13),
  `(1/8) (f'_G(ψ, s_ψ x₁) − f_G(ψ, x₁))`. -/
  lhs_eq : ∀ F, L.lhs F =
    (1 / 8 : ℂ) * (C.endo (C.sPsi * x₁) (L.member F) - C.op x₁ (L.member F))
  /-- The local data at the place `v`. -/
  place : PlaceExpansion.{uS, uH, uV, uW, uB, uR, uQ} C
  /-- (4.2.4)–(4.2.5): the component terms of `f = f_v f^v` factorize. -/
  factorizes : place.Factorizes
  /-- (5.4.8)–(5.4.9): the expansions in the basis `T(G_v)`. -/
  expands : place.Expands
  /-- A triple `(M_v, π_v, r)` represents a class of the form `(M_v, σ_v, 1)` only
  if `r = 1`. -/
  trivialOnlyAtOne : place.TrivialOnlyAtOne
  /-- (5.4.1)(c): the image `r_v(x₁)` in `R_{ψ_v}` is nontrivial. -/
  regular : place.Regular C.ell
  /-- Corollary 3.5.3 at the place `v` for the spectral side `L`. -/
  vanishing : L.SupplementaryVanishing place

/-- A global pair `(G, ψ)` in one of the two exceptional families (4.5.11),
`ψ = 2ψ₁ ⊞ ψ₂ ⊞ ⋯ ⊞ ψ_r`, or (4.5.12), `ψ = 3ψ₁ ⊞ ψ₂ ⊞ ⋯ ⊞ ψ_r`, of Arthur's
Proposition 4.5.1, with the expansion (4.5.13) of
`0S^G_disc,ψ(f) − tr R^G_disc,ψ(f)` and the vanishing of both terms established at
the end of the proof of that proposition. -/
structure ExceptionalPair.{uS, uH} where
  /-- The component-indexed terms of `(G, ψ)`. -/
  C : ComponentTerms.{uS, uH}
  /-- `f ↦ tr R^G_disc,ψ(f)`. -/
  trR : C.H → ℂ
  /-- `f ↦ 0S^G_disc,ψ(f)`. -/
  zeroS : C.H → ℂ
  /-- The positive constant `C_ψ = m_ψ |𝒮_ψ|⁻¹` of (4.3.5). -/
  Cpsi : ℝ
  Cpsi_pos : 0 < Cpsi
  /-- The coefficient `i_ψ(x)`, the same for every `x ∈ 𝒮_ψ` (Arthur computes
  `i_ψ(x) = -1/4` in the case (4.5.11)). -/
  iPsi : ℝ
  iPsi_ne_zero : iPsi ≠ 0
  /-- (4.5.13): `0S^G_disc,ψ(f) − tr R^G_disc,ψ(f) =
  C_ψ ∑_{x ∈ 𝒮_ψ} i_ψ(x) ε^G_ψ(x) (f_G(ψ, x) − f'_G(ψ, s_ψ x))`. -/
  zeroS_sub_trR : ∀ f, zeroS f - trR f = (Cpsi : ℂ) *
    ∑ y, (iPsi : ℂ) * ((C.sign y : ℤ) : ℂ) * (C.op y f - C.endo (C.sPsi * y) f)
  /-- End of the proof of Proposition 4.5.1: `tr R^G_disc,ψ(f) = 0`. -/
  trR_eq_zero : ∀ f, trR f = 0
  /-- End of the proof of Proposition 4.5.1: `0S^G_disc,ψ(f) = 0`. -/
  zeroS_eq_zero : ∀ f, zeroS f = 0

end ArthurSummed

open ArthurSummed ComponentTerms in
/-- The restricted summed comparison of Arthur §6.4: in the elliptic case (6.4.1)
with `r > 1` and with `q = r = 1` it holds on the elliptic set `𝒮_ψ,ell`; for the
companion `(G^∨, ψ)` of the case `q = r = 1` and for the exceptional families
(4.5.11), (4.5.12) it holds on the full component group. -/
def ArthurSummedStatement.{uS, uH, uS', uH', uM, uJ, uV, uW, uB, uR, uQ,
    uX, uF, uT, uI, uP, uK, uA, uZ} : Prop :=
  (∀ P : EllipticPair.{uS, uH, uM, uJ, uV, uW, uB, uR, uQ},
    SummedOn.{uS, uH, uX, uF, uT, uI, uP, uK, uA, uZ} P.C P.C.ell) ∧
  (∀ P : DoubledPair.{uS, uH, uS', uH', uM, uJ, uV, uW, uB, uR, uQ},
    SummedOn.{uS, uH, uX, uF, uT, uI, uP, uK, uA, uZ} P.C P.C.ell ∧
      SummedOn.{uS', uH', uX, uF, uT, uI, uP, uK, uA, uZ} P.Cv Finset.univ) ∧
  (∀ P : ExceptionalPair.{uS, uH},
    SummedOn.{uS, uH, uX, uF, uT, uI, uP, uK, uA, uZ} P.C Finset.univ)

end Langlands.Endoscopy.Tempered
