# Flat families of sections and conjugate characters on a cover of GL_r

The module `Langlands.Covering.GenuineEisensteinContinuation` defines the data in which the
meromorphic continuation and the functional equations of Eisenstein series induced from the Borel
subgroup of `GL_r` are stated, for a group over `GL_r(𝔸_K)`: the Iwasawa height of an adelic
matrix, the unramified characters `‖·‖^ν` of the diagonal torus, flat families of sections, and
conjugation of characters. All declarations are in the namespace
`Langlands.Covering.GenuineAutomorphic`. Besides the definitions, the module proves one lemma,
`IsConjugateCharacter.apply_eq`, the value formula for conjugate characters.

## Setting

`K` is a number field and `r` a natural number. `AdelicGL K r` is `GL_r(𝔸_K)`, and `Ideles K` the
idele group, with the normalized idele norm `IdeleAbsoluteValue.full K`, written `‖·‖` below.
`E` is a group, and in `IsFlatBorelFamily` a homomorphism `p : E →* AdelicGL K r` is given.

The declarations use the number-field adelic interfaces (`[NumberField K]`). Kazhdan–Patterson
§II.1 also treats global function fields; that case lies outside the scope of this module, as
recorded in the section on global Eisenstein series of the Kazhdan–Patterson coverage ledger
`notes/covering/kazhdan-patterson-local-ledger.md`. Over a function field the idele norms lie in
`q^ℤ`, so `ν ↦ ‖·‖^ν` is periodic in each coordinate with period `2πi / log q`, and a comparison of
parameters there has to account for this periodicity.

## The Iwasawa diagonal and the height character

- `IsBorelIwasawaDiagonal x t`, for `x : AdelicGL K r` and `t : Fin r → Ideles K`: there are
  `β κ : AdelicGL K r` with `x = β κ`, `β` upper triangular and `κ` in the standard compact
  subgroup `standardCompact K r` (the predicate `IsStandardIwasawaFactorization` of
  `Langlands.Global.AdelicGLIwasawa`), such that the diagonal entries of `β` are the ideles `t`.

  Every `x` has such a factorization (`exists_isStandardIwasawaFactorization`), so some `t`
  satisfies the predicate. The norms `‖tᵢ‖` do not depend on the factorization: if
  `β κ = β' κ'` are two of them, then `β'⁻¹ β = κ' κ⁻¹` is upper triangular and lies in the
  standard compact subgroup. At every place, an upper triangular matrix in the orthogonal or
  unitary group, or in `GL_r` of the integers, has diagonal entries of absolute value one. Hence
  the diagonals of `β` and `β'` differ by ideles of norm one. This is explanation; the module does
  not prove it.
- `borelHeightCharacter ν t = ∏ᵢ ‖tᵢ‖^{νᵢ}` for `ν : Fin r → ℂ`, with the real number `‖tᵢ‖ > 0`
  raised to the complex power `νᵢ`. For `t` the Iwasawa diagonal of `x`, this is
  `exp ⟨ν, H(x)⟩`, where `H(x) = (log ‖tᵢ‖)ᵢ` is the Iwasawa height of `x` for the Borel subgroup.
  On the diagonal torus it is the unramified character `‖·‖^ν`, and
  `exp ⟨ν, H(b x)⟩ = ‖b‖^ν exp ⟨ν, H(x)⟩` for `b` upper triangular, with `‖b‖^ν` evaluated at the
  diagonal of `b`.

### The twists of the sources

The exponent `ν` ranges over all of `ℂʳ`, one coordinate for each diagonal entry. Both cited
sources use only the subspace `∑ᵢ νᵢ = 0`:

- Kazhdan–Patterson (p. 108) twist a quasicharacter `ω` by `ω_s(h) = ∏_{α ∈ Φ} ‖h^α‖^{s(α)}` for
  `s = ∑_{α ∈ Φ} s(α) α` in `Φ(ℂ) = Φ(ℤ) ⊗ ℂ`, the complexified span of the roots (p. 57). Here
  `Φ` is the set of roots, the pairs `(i, j)` with `i ≠ j`, and `h^α = hᵢ / hⱼ` for `α = (i, j)`
  and `h = diag(hₖ)` (p. 39), that is, `α = e_i − e_j` in the coordinates of `ℂʳ`. Writing `s` in
  these coordinates gives `ν = ∑_{(i, j) ∈ Φ} s(i, j) (e_i − e_j)`, and then
  `ω_s(h) = borelHeightCharacter ν (hₖ)ₖ`, with `∑ᵢ νᵢ = 0`. As the roots span the subspace
  `∑ᵢ νᵢ = 0`, every `ν` in it arises. These are the twists of the component `Ω_ω = {ω_s ω}` of
  `ω`.
- Mœglin–Waldspurger (II.1.5, p. 85) twist by `λ ∈ X_M^G`, which by I.1.4 (6) (p. 7) are the
  unramified characters of `M` trivial on the central subgroup `Z_G`. For the Borel subgroup of
  `GL_r`, `M` is the diagonal torus, `λ = ‖·‖^ν`, and triviality on the scalar ideles `z` says
  `‖z‖^{∑ᵢ νᵢ} = 1` for all `z`. Over a number field `‖z‖` takes every positive real value, so
  `∑ᵢ νᵢ = 0`.

On this subspace the twist is trivial on the scalar ideles, so it does not change the restriction
of a character to the centre. For `r ≥ 1`, every `ν ∈ ℂʳ` is `ν⁰ + s (1, …, 1)` with `∑ᵢ ν⁰ᵢ = 0` and
`s = (∑ᵢ νᵢ) / r`, and `borelHeightCharacter ν t = borelHeightCharacter ν⁰ t · ‖∏ᵢ tᵢ‖^s`. The second
factor is the determinant twist: on the Iwasawa diagonal of `x` it is `‖det x‖^s`, because the
compact factor has determinant of norm one. The full-coordinate twist thus combines the twists of
the sources with the separate twist by `‖det‖^s`; for example `ν = (1, 1)` on `GL₂` is the
determinant twist with `s = 1`, which changes the central character by `‖z‖²` on the scalar ideles.

## Flat families

`IsFlatBorelFamily p f₀ F`, for `f₀ : E → ℂ` and `F : (Fin r → ℂ) → E → ℂ`: for every `ν`, every
`g ∈ E` and every Iwasawa diagonal `t` of `p g`, `F ν g = borelHeightCharacter ν t * f₀ g`. So
`F ν = exp ⟨ν, H(p(·))⟩ f₀`, the flat family through `f₀` (the "flat sections" of the theory of
Eisenstein series), and `F 0 = f₀`. By the independence above, `F` is determined by `f₀`, and it
exists. If `f₀` transforms on the left under the preimage of the Borel subgroup by a character
`χ` times `δ_B^{1/2}`, then `F ν` transforms by `χ ‖·‖^ν δ_B^{1/2}`, by the formula for
`exp ⟨ν, H(b x)⟩` above. The height character is right invariant under the standard compact
subgroup, so the right translate of `F ν` by an element over the standard compact subgroup is the
right translate of `f₀` multiplied by `exp ⟨ν, H(p(·))⟩`. These explanations are not proved in the
module.

## Conjugate characters

`IsConjugateCharacter x χ χ'`, for a subgroup `M` of `E`, `x ∈ E` and characters
`χ χ' : M →* ℂˣ`, has two parts:

1. `x` lies in the normalizer `Subgroup.normalizer (M : Set E)`: `m ∈ M ↔ x m x⁻¹ ∈ M` for every
   `m ∈ E`, so conjugation by `x` maps `M` onto itself;
2. `χ' = χ ∘ (m ↦ x⁻¹ m x)` as homomorphisms on the whole of `M`. Here `m ↦ x⁻¹ m x` is the
   automorphism `M.normalizerMonoidHom x⁻¹` of `M` (Mathlib's conjugation action of the
   normalizer, `g • m = g m g⁻¹`, applied to the inverse of `x` in the normalizer).

The lemma `IsConjugateCharacter.apply_eq` states the values: `χ'(m) = χ(m₀)` whenever
`m₀ = x⁻¹ m x`. The normalizer condition is needed for this to be a transport of `χ` to all of
`M`. Without it, a condition of the form "`χ'(x m x⁻¹) = χ(m)` whenever `x m x⁻¹ ∈ M`" only
compares the characters on `M ∩ x⁻¹ M x`, which may be trivial (for the diagonal elements
`diag(a, 1)` of `GL₂` and `x` the coordinate swap it is the identity, and every pair of characters
would qualify).

For a cover of `GL_r`, `M` the preimage of a subgroup of the diagonal torus normalized by
permutation matrices, and `x` a lift of the permutation matrix `P_w`, the normalizer condition
holds, because conjugation by `x` covers conjugation by `P_w`, and `χ'` is the character
`ʷχ(h) = χ(w⁻¹ h w)` of Kazhdan–Patterson (p. 59; used on p. 110 for `I_w : 𝓕₀(ω) → 𝓕₀(ʷω)` and
on p. 111 in the functional equations). The local analogue in the Library is `kpWeylTwist` of
`Langlands.Covering.KazhdanPatterson.TorusWeylTwist`, built from the automorphism
`torusPermutationConj` of the torus preimage. For `χ = ‖·‖^ν` on the torus, `ʷχ = ‖·‖^{wν}` with
`(wν)ᵢ = ν (w⁻¹ i)`, as `P_w` sends `e_b` to `e_{w b}`.

## Sources and provenance

The definitions are derived. They make explicit, for a group over `GL_r(𝔸_K)`, the objects in the
statement of the meromorphic continuation of Eisenstein series:

- D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59 (1984), registered
  source `kazhdan-patterson-1984-metaplectic-forms`,
  [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770): §0.1, printed p. 39 (PDF p. 6),
  the roots `(i, j)` and `h^α`; §I.1, printed p. 57 (PDF p. 24), the space `Φ(ℂ)`, and printed
  p. 59 (PDF p. 26), the character `ʷω`; §II.1: printed p. 108 (PDF
  p. 75), the parametrization `s ↦ ω ω_s` of the component of `ω` in the set `Ω` of
  quasicharacters, the spaces `𝓕₀(ω)` as the fibres of a trivial holomorphic vector bundle over
  `Ω`, and the spaces `𝓕₀(U)` of its holomorphic sections over open sets `U ⊂ Ω`; printed p. 110
  (PDF p. 77), the characters `ʷω` and the operators `I_w : 𝓕₀(ω) → 𝓕₀(ʷω)`; printed p. 111 (PDF
  p. 78), Theorem II.1.3.
- C. Mœglin and J.-L. Waldspurger, *Spectral Decomposition and Eisenstein Series*, Cambridge
  University Press, 1995, chapter collection registered as
  `moeglin-waldspurger-1995-spectral-decomposition`: II.1.5, printed pp. 85–86 (PDF pp. 8–9 of
  the chapter file `06.1_pp_78_100_Definitions.pdf`, registered as
  `moeglin-waldspurger-1995-eisenstein-definitions`,
  [DOI 10.1017/CBO9780511470905.007](https://doi.org/10.1017/CBO9780511470905.007)), the
  functions `λφ = (λ ∘ m_P) φ` for characters `λ` of `M`, where `m_P` is the Levi component of the
  Iwasawa decomposition, and the Eisenstein series `E(λφ, π ⊗ λ)`. The family `λ ↦ λφ` is the
  flat family through `φ`. Chapter I.1 (pp. 1–18, registered as
  `moeglin-waldspurger-1995-hypotheses-notation`,
  [DOI 10.1017/CBO9780511470905.003](https://doi.org/10.1017/CBO9780511470905.003)), I.1.4 (6),
  printed p. 7: the space `X_M^G` of the characters `λ`.

The Iwasawa diagonal replaces the height map `H` on `GL_r(𝔸_K)` by a predicate on the diagonal of
an Iwasawa factorization; the height character is written multiplicatively. PDF page numbers count
from one.
