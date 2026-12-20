import Langlands.Endoscopy.Tempered.ComponentLocalization
import Langlands.Endoscopy.Tempered.SupplementaryVanishing
import Langlands.Endoscopy.Tempered.MokComponents

/-! # The restricted summed comparison of Mok, Proposition 7.4.1

The global identities (7.4.5) and (7.4.6) of Mok, *Endoscopic classification of
representations of quasi-split unitary groups*, Proposition 7.4.1, for the three
cases (7.4.1)–(7.4.3), derived from their global inputs: in case (1), the identity
(6.2.2) of Proposition 6.2.1 (`r > 1`) or (6.2.10) of Proposition 6.2.2 (`q = r = 1`,
with the companion pair `(G^∨, ψ^∨)`) together with the hypotheses of the vanishing
argument of Propositions 6.4.4 and 6.4.5; in cases (2) and (3), the expansion
(5.7.14), the constant (5.7.15) and the vanishing (5.7.22) of the proof of
Proposition 5.7.4, which give (5.7.23) of Corollary 5.7.5. The components of the
local group `𝒮_φ` of `MokComponents` index the identities through the isomorphism
`x ↦ ẋ` of (7.3.5), and the conclusions include `Summed` for every restricted
comparison localized at the summation range. -/

noncomputable section
open scoped Classical

namespace Langlands.Endoscopy.Tempered

universe uS uH uM uG uHv uHw uB uR uK uX uF uT uI uP uL uA uZ

namespace MokSummed

open MokComponents

/-- The global data of the spectral side of Mok (6.2.2) and (6.2.10): the compatible
families `F = {f^* ∈ H̃(G^*) : G^* ∈ Ẽ_simp(N)}`, the function `f ∈ H̃(G)` of a
family, the set `Ẽ_simp(N)`, the constants `ι̃(N, G^*)`, and the distributions
`F ↦ tr R^{G^*}_{disc,ψ^N}(f^*)`. -/
structure GlobalFamilies (C : ComponentTerms.{uS,uH}) where
  /-- The compatible families `F`. -/
  Fam : Type uM
  /-- The function `f ∈ H̃(G)` of a family. -/
  member : Fam → C.H
  /-- Every `f ∈ H̃(G)` belongs to some compatible family. -/
  embeds : ∀ f : C.H, ∃ F : Fam, member F = f
  /-- The set `Ẽ_simp(N)` of simple twisted endoscopic data. -/
  Gs : Type uG
  [fintypeGs : Fintype Gs]
  /-- The constant `ι̃(N, G^*)`. -/
  iota : Gs → ℂ
  /-- The distribution `F ↦ tr R^{G^*}_{disc,ψ^N}(f^*)`. -/
  trR : Gs → Fam → ℂ

attribute [instance] GlobalFamilies.fintypeGs

namespace GlobalFamilies

variable {C : ComponentTerms.{uS,uH}} (Q : GlobalFamilies.{uS,uH,uM,uG} C)

/-- The spectral side `∑_{G^*} ι̃(N, G^*) tr R^{G^*}_{disc,ψ^N}(f^*)` of Mok (6.2.2),
one piece for each `G^* ∈ Ẽ_simp(N)`. -/
def spectral : SpectralSide.{uS,uH,uM,uG} C where
  Fam := Q.Fam
  member := Q.member
  J := Q.Gs
  piece g F := Q.iota g * Q.trR g F

/-- The spectral side of Mok (6.2.10): the pieces of `spectral` and one further piece
`extra`, the companion term (6.4.21). -/
def spectralWith (extra : Q.Fam → ℂ) : SpectralSide.{uS,uH,uM,uG} C where
  Fam := Q.Fam
  member := Q.member
  J := Option Q.Gs
  piece j F := j.elim (extra F) fun g => Q.iota g * Q.trR g F

end GlobalFamilies

/-- Case (1) of Mok §7.4 with `r > 1`: a global pair `(Ġ, φ̇)` with
`φ̇^N = 2φ̇_1 ⊕ ⋯ ⊕ 2φ̇_q ⊕ φ̇_{q+1} ⊕ ⋯ ⊕ φ̇_r` as in (6.2.1), its component-indexed
terms `C`, the isomorphism (7.3.5) from the local component group, the identity (6.2.2)
of Proposition 6.2.1, and the hypotheses at a place `v` of the vanishing argument of
Proposition 6.4.4. -/
structure EllipticPair (q r : ℕ) where
  one_le_q : 1 ≤ q
  q_le_r : q ≤ r
  one_lt_r : 1 < r
  /-- The component-indexed terms of `(Ġ, φ̇)`. -/
  C : ComponentTerms.{uS,uH}
  /-- `φ̇` is generic: `s_φ̇ = 1` and `ε^Ġ_φ̇ = 1`. -/
  generic : C.Generic
  /-- The isomorphism `x ↦ ẋ` of (7.3.5) from `𝒮_φ` to `𝒮_φ̇`. -/
  loc : Case1 q r ≃* C.S
  /-- It carries `𝒮_{φ,ell}` onto `𝒮_{φ̇,ell}`. -/
  ell_eq : C.ell = (ell1 q r).map loc.toEquiv.toEmbedding
  /-- The compatible families and the distributions `tr R^{G^*}_{disc,φ̇^N}`. -/
  Q : GlobalFamilies.{uS,uH,uM,uG} C
  /-- `ι̃(N, G^*) = 1/2` for both elements of `Ẽ_simp(N)`. -/
  iota_eq : ∀ g, Q.iota g = 1 / 2
  /-- Mok (6.2.2), with the constant `c = 1/2^{q+r-t+1}` of the proof of
  Proposition 6.2.1. -/
  identity : ∀ F, Q.spectral.lhs F =
    (1 / 2 ^ (q + r - tIndex q r + 1) : ℂ) * C.signedSum C.ell (Q.member F)
  /-- The data at the place `v` of Mok (6.4.1)(c). -/
  P : PlaceExpansion.{uS,uH,uHv,uHw,uB,uR,uK} C
  factorizes : P.Factorizes
  expands : P.Expands
  trivialOnlyAtOne : P.TrivialOnlyAtOne
  regular : P.Regular C.ell
  /-- Mok, Proposition 4.3.9, for the spectral side of (6.2.2) at `v`. -/
  supplementary : Q.spectral.SupplementaryVanishing P

/-- Case (1) of Mok §7.4 with `q = r = 1`: `φ̇^N = 2φ̇_1` as in (6.2.9), the companion
pair `(Ġ^∨, φ̇^∨)` with `S_{φ̇^∨} = Sp(2, ℂ)`, the identity (6.2.10) of
Proposition 6.2.2 with the companion term (6.4.21), its descent, and the hypotheses of
the vanishing argument of Proposition 6.4.5. -/
structure DoubledPair where
  /-- The component-indexed terms of `(Ġ, φ̇)`. -/
  C : ComponentTerms.{uS,uH}
  generic : C.Generic
  /-- The isomorphism (7.3.5); `𝒮_φ` has order two. -/
  loc : Case1 1 1 ≃* C.S
  /-- `𝒮_{φ̇,ell} = {x_1}`, the image of the nontrivial element. -/
  ell_eq : C.ell = (ell1 1 1).map loc.toEquiv.toEmbedding
  /-- The component-indexed terms of the companion pair `(Ġ^∨, φ̇^∨)`. -/
  Cv : ComponentTerms.{uS,uH}
  genericV : Cv.Generic
  /-- `𝒮_{φ̇^∨}` is trivial, the group of case (2) with `r = 1`. -/
  locV : Case2 1 ≃* Cv.S
  Q : GlobalFamilies.{uS,uH,uM,uG} C
  iota_eq : ∀ g, Q.iota g = 1 / 2
  /-- The function `f^∨ ∈ H̃(G^∨)` of a family. -/
  memberV : Q.Fam → Cv.H
  memberV_surjective : Function.Surjective memberV
  /-- The linear form `f^∨ ↦ (f^∨)_{M^∨}(φ̇_{1,M^∨})` of the Siegel Levi subgroup. -/
  leviTerm : Cv.H → ℂ
  /-- Descent, as in the proof of Proposition 6.2.2:
  `(f^∨)'_{G^∨}(φ̇^∨, x^∨_1) = (f^∨)_{M^∨}(φ̇_{1,M^∨})`. -/
  descent : ∀ g, Cv.endo 1 g = leviTerm g
  /-- Mok (6.2.10), the companion term (6.4.21) on the left. -/
  identity : ∀ F, (Q.spectralWith fun F =>
      (1 / 8 : ℂ) * (leviTerm (memberV F) - Cv.op 1 (memberV F))).lhs F =
    (1 / 8 : ℂ) * C.signedSum C.ell (Q.member F)
  P : PlaceExpansion.{uS,uH,uHv,uHw,uB,uR,uK} C
  factorizes : P.Factorizes
  expands : P.Expands
  trivialOnlyAtOne : P.TrivialOnlyAtOne
  regular : P.Regular C.ell
  /-- Mok, Proposition 4.3.9, for the spectral side of (6.2.10) at `v`; the companion
  piece is a nonnegative combination of characters by (6.4.22). -/
  supplementary : (Q.spectralWith fun F =>
      (1 / 8 : ℂ) * (leviTerm (memberV F) - Cv.op 1 (memberV F))).SupplementaryVanishing P

/-- Cases (2) and (3) of Mok §7.4: a global pair as in (5.7.12) or (5.7.13), with
component group `Components odd`, the distributions `0S^G_{disc,ψ^N}` and
`tr R^G_{disc,ψ^N}`, the expansion (5.7.14) with the constant (5.7.15), and the
vanishing (5.7.22) established in the proof of Proposition 5.7.4. -/
structure ExceptionalPair {ι : Type} [Fintype ι] (odd : ι → Bool) where
  C : ComponentTerms.{uS,uH}
  generic : C.Generic
  /-- The isomorphism (7.3.5) from `𝒮_φ`. -/
  loc : Components odd ≃* C.S
  /-- The stable distribution `f ↦ 0S^G_{disc,ψ^N}(f)`. -/
  zeroS : C.H → ℂ
  /-- The distribution `f ↦ tr R^G_{disc,ψ^N}(f)`. -/
  trR : C.H → ℂ
  /-- The coefficient `i_ψ(x)`. -/
  iPsi : C.S → ℂ
  /-- Mok (5.7.15). -/
  iPsi_eq : ∀ x, iPsi x = -1 / 4
  /-- Mok (5.7.14). -/
  expansion : ∀ f, zeroS f - trR f =
    (1 / (Fintype.card C.S : ℂ)) *
      ∑ x, ((C.sign x : ℤ) : ℂ) * iPsi x * (C.op x f - C.endo (C.sPsi * x) f)
  /-- Mok (5.7.22). -/
  trR_eq_zero : ∀ f, trR f = 0
  /-- The vanishing of `0S^G_{disc,ψ^N}`, the end of the proof of Proposition 5.7.4. -/
  zeroS_eq_zero : ∀ f, zeroS f = 0

/-- The conclusion in case (1), `r > 1`: `Summed` on `𝒮_{φ̇,ell}` (with the generic form
of the signed sum), the identity (7.4.5) indexed by `𝒮_{φ,ell}`, the vanishing of
`tr R^{G^*}_{disc,φ̇^N}` (Proposition 6.4.4), and the range statement of
Remark 7.4.2. -/
def EllipticPair.Conclusion {q r : ℕ}
    (E : EllipticPair.{uS,uH,uM,uG,uHv,uHw,uB,uR,uK} q r) : Prop :=
  ComponentTerms.SummedOn.{uS,uH,uX,uF,uT,uI,uP,uL,uA,uZ} E.C E.C.ell ∧
  (∀ f, ∑ x ∈ ell1 q r, (E.C.endo (E.loc x) f - E.C.op (E.loc x) f) = 0) ∧
  (∀ g F, E.Q.trR g F = 0) ∧
  IsTorsor ((levi (odd1 q r)).map E.loc.toMonoidHom) E.C.ell

/-- The conclusion in case (1), `q = r = 1`: the conclusion of the elliptic case, the
vanishing of the companion term (6.4.21), `Summed` for the companion pair on its
whole (trivial) component group, with the identity indexed by `𝒮_{φ^∨}`, and the range
statement of Remark 7.4.2. -/
def DoubledPair.Conclusion (E : DoubledPair.{uS,uH,uM,uG,uHv,uHw,uB,uR,uK}) : Prop :=
  ComponentTerms.SummedOn.{uS,uH,uX,uF,uT,uI,uP,uL,uA,uZ} E.C E.C.ell ∧
  (∀ f, ∑ x ∈ ell1 1 1, (E.C.endo (E.loc x) f - E.C.op (E.loc x) f) = 0) ∧
  (∀ g F, E.Q.trR g F = 0) ∧
  (∀ g, E.leviTerm g - E.Cv.op 1 g = 0) ∧
  ComponentTerms.SummedOn.{uS,uH,uX,uF,uT,uI,uP,uL,uA,uZ} E.Cv Finset.univ ∧
  (∀ g, ∑ x : Case2 1, (E.Cv.endo (E.locV x) g - E.Cv.op (E.locV x) g) = 0) ∧
  IsTorsor ((levi (odd1 1 1)).map E.loc.toMonoidHom) E.C.ell

/-- The conclusion in cases (2) and (3): (5.7.23) of Corollary 5.7.5, `Summed` on the
whole component group, the identity (7.4.6) indexed by `𝒮_φ`, and the range statement
of Remark 7.4.2. -/
def ExceptionalPair.Conclusion {ι : Type} [Fintype ι] {odd : ι → Bool}
    (E : ExceptionalPair.{uS,uH} odd) : Prop :=
  (∀ f, ∑ x, ((E.C.sign x : ℤ) : ℂ) * (E.C.op x f - E.C.endo (E.C.sPsi * x) f) = 0) ∧
  ComponentTerms.SummedOn.{uS,uH,uX,uF,uT,uI,uP,uL,uA,uZ} E.C Finset.univ ∧
  (∀ f, ∑ x : Components odd, (E.C.endo (E.loc x) f - E.C.op (E.loc x) f) = 0) ∧
  IsTorsor ((levi odd).map E.loc.toMonoidHom) Finset.univ

end MokSummed

open MokSummed MokComponents in
/-- Mok, Proposition 7.4.1, with the restricted comparisons localized at the summation
ranges: case (1) with `1 ≤ q ≤ r`, `r > 1`; case (1) with `q = r = 1`; case (2) with
`r ≥ 2`; case (3) with `r ≥ 1`. -/
def MokSummedStatement : Prop :=
  (∀ {q r : ℕ} (E : EllipticPair.{uS,uH,uM,uG,uHv,uHw,uB,uR,uK} q r),
    E.Conclusion.{uS,uH,uM,uG,uHv,uHw,uB,uR,uK,uX,uF,uT,uI,uP,uL,uA,uZ}) ∧
  (∀ E : DoubledPair.{uS,uH,uM,uG,uHv,uHw,uB,uR,uK},
    E.Conclusion.{uS,uH,uM,uG,uHv,uHw,uB,uR,uK,uX,uF,uT,uI,uP,uL,uA,uZ}) ∧
  (∀ r : ℕ, 2 ≤ r → ∀ E : ExceptionalPair.{uS,uH} (odd2 r),
    E.Conclusion.{uS,uH,uX,uF,uT,uI,uP,uL,uA,uZ}) ∧
  (∀ r : ℕ, 1 ≤ r → ∀ E : ExceptionalPair.{uS,uH} (odd3 r),
    E.Conclusion.{uS,uH,uX,uF,uT,uI,uP,uL,uA,uZ})

end Langlands.Endoscopy.Tempered
