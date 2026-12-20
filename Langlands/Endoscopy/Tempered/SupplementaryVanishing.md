# The supplementary vanishing argument at a place with nontrivial local R-group

Module: `Langlands.Endoscopy.Tempered.SupplementaryVanishing`.

## Source

- Arthur, *The endoscopic classification of representations*, Corollary 3.5.3
  (with (3.5.12)), the factorization (4.2.4)–(4.2.5), and the proofs of Lemmas 5.4.3
  and 5.4.4, in particular (5.4.1)(c) and (5.4.8)–(5.4.10).
- Mok, *Endoscopic classification of representations of quasi-split unitary groups*
  (arXiv:1206.0882v5), Proposition 4.3.9 (the analogue of Arthur's Corollary 3.5.3),
  (6.4.1)(c), and the proofs of Propositions 6.4.4 and 6.4.5, in particular
  (6.4.17)–(6.4.18). Mok states that the proof of Proposition 6.4.4 is that of
  Arthur's Lemma 5.4.3, and that the proof of Proposition 6.4.5 differs only by the
  extra term (6.4.21).

In those proofs a global identity expresses a nonnegative spectral expression as a
constant times the elliptic signed sum `∑_{x ∈ 𝒮_{ψ,ell}} ε(x) (f'_G(ψ, sx) - f_G(ψ, x))`.
At a place `v` chosen so that the image of every elliptic component in the local
`R`-group is nontrivial, the factorization and the expansions in the basis `T(G_v)`
rewrite the signed sum of a decomposable function `f_v f^v` as
`∑_{τ_v} d(τ_v, f^v) f_{v,G}(τ_v)` with `d` vanishing on the classes `(M_v, σ_v, 1)`.
Corollary 3.5.3 then forces the spectral expression and the coefficients to vanish.
This module records the data of that argument, its input (the conclusion of
Corollary 3.5.3), and proves the passage to the vanishing.

The global data are those of `ComponentTerms` (module
`Langlands.Endoscopy.Tempered.ComponentSum`): the component group, the sign
character, `s_ψ`, and the operator and endoscopic linear forms `op`, `endo`, with
`signedSum T f = ∑_{x ∈ T} ε(x) (endo (s_ψ x) f - op x f)`.

## Data at the place `v`: `PlaceExpansion C`

- `Hv`, `Hw`: the test functions at `v` and away from `v`; `prod fv fw` is the
  decomposable function `f = f_v f^v`.
- `opv`, `endov`, `opw`, `endow`: the local factors `f_{v,G}(ψ_v, x_v)`,
  `f'_{v,G}(ψ_v, x_v)` and the factors away from `v`, `f^v_G(ψ^v, x^v)`,
  `(f^v)'_G(ψ^v, x^v)`.
- `T` with `Θ : T → Hv → ℂ`: the basis `T(G_v)` and its linear forms
  `f_v ↦ f_{v,G}(τ_v)`; `trivialR τ` marks the classes represented by a triple
  `(M_v, σ_v, 1)`.
- `R` with `rv : C.S → R`: the local `R`-group and the image `r_v(x)` of a global
  component.
- `Pi` (finite) with `triple : Pi → R → T`: the packet `Π̃_{ψ_v}(M_v)` and the class of
  the triple `(M_v, π_v, r)`; `a`, `a'` are the coefficients `a(π_v, x_v)`,
  `a'(π_v, x_v)` of the expansions.

Hypotheses on these data:

- `Factorizes`: `f_G(ψ, x) = f_{v,G}(ψ_v, x_v) f^v_G(ψ^v, x^v)` and the same for the
  endoscopic forms, for decomposable `f` (Arthur (4.2.4)–(4.2.5)).
- `Expands`: `f_{v,G}(ψ_v, x_v) = ∑_{π_v} a(π_v, x_v) f_{v,G}(M_v, π_v, r_v(x))` and
  the same with `a'` for `f'_{v,G}(ψ_v, x_v)` (Arthur (5.4.8)–(5.4.9), Mok
  (6.4.17)–(6.4.18)).
- `TrivialOnlyAtOne`: a triple `(M_v, π_v, r)` is of the form `(M_v, σ_v, 1)` only when
  `r = 1`.
- `Regular E`: `r_v(x) ≠ 1` for every `x ∈ E` (Arthur (5.4.1)(c), Mok (6.4.1)(c), for
  `E = 𝒮_{ψ,ell}`).

Derived objects:

- `support E`: the classes of the triples `(M_v, π_v, r_v(x))`, `π_v ∈ Π̃_{ψ_v}(M_v)`,
  `x ∈ E`.
- `coeff c E τ fw`: the coefficient `d(τ_v, f^v)` of Arthur (5.4.10),
  `c ∑_{x ∈ E} ∑_{π_v} (a'(π_v, x_v) (f^v)'_G(ψ^v, x^v) - a(π_v, x_v) f^v_G(ψ^v, x^v))`,
  the inner sum over the `π_v` with `(M_v, π_v, r_v(x))` in the class `τ_v`.

## The spectral side: `SpectralSide C`

`Fam` is the type of compatible families `F`, `member F` the function attached to `G`,
and `piece : J → Fam → ℂ` finitely many pieces of the spectral side (the terms
`ι(N, G^*) tr R^{G^*}_{disc,ψ}(f^*)` and, in the companion case, the term (6.4.21) of
Mok or its analogue (5.2.12) in Arthur). Their sum is `lhs F`. `Embeds` says that every
`f ∈ H̃(G)` is attached to some family.

`SupplementaryVanishing L P` is the conclusion of Arthur's Corollary 3.5.3 (Mok,
Proposition 4.3.9) for the pieces of `L` at the place of `P`: for every finite set `U`
of classes and every coefficient `d` vanishing on the classes in `U` of the form
`(M_v, σ_v, 1)`, if `lhs F = ∑_{τ ∈ U} d(τ, f^v) f_{v,G}(τ)` whenever the function of
`F` attached to `G` is `f_v f^v`, then every piece and every coefficient `d(τ, f^v)`,
`τ ∈ U`, vanish. The pieces are linear combinations of irreducible characters with
nonnegative coefficients `c_G(π)`, and Corollary 3.5.3 asserts that these coefficients
vanish; the vanishing of the pieces is the consequence recorded here. The hypotheses
of the corollary on `d` that are automatic for `coeff` (finite support depending only
on a Hecke type, invariance under outer automorphisms) are not part of the condition.

## Proved results

- `PlaceExpansion.coeff_eq_zero_of_trivialR`: under `TrivialOnlyAtOne` and
  `Regular E`, `coeff c E τ fw = 0` for every class `τ` of the form `(M_v, σ_v, 1)`;
  no triple `(M_v, π_v, r_v(x))` with `x ∈ E` is of that form.
- `PlaceExpansion.signedSum_prod_eq`: for a generic parameter (`s_ψ = 1`, trivial sign
  character), under `Factorizes` and `Expands`,
  `c · signedSum E (f_v f^v) = ∑_{τ ∈ support E} coeff c E τ f^v · f_{v,G}(τ)`. This
  is the regrouping of Arthur (5.4.10) and Mok (6.4.18).
- `SpectralSide.vanishing`: the argument of Arthur's Lemma 5.4.3 and Mok's
  Proposition 6.4.4. If `lhs F = c · signedSum E (member F)` for every family, with
  `c ≠ 0`, the families embed, the parameter is generic, and `Factorizes`, `Expands`,
  `TrivialOnlyAtOne`, `Regular E` and `SupplementaryVanishing L P` hold, then every
  piece vanishes and `signedSum E f = 0` for every `f`. The proof applies
  `SupplementaryVanishing` with `U = support E` and `d = coeff c E`, then divides the
  vanishing left side by `c`.

Arthur's Lemma 5.4.4 and Mok's Proposition 6.4.5 (the case `q = r = 1`) use the same
argument with one additional piece, the companion term.
