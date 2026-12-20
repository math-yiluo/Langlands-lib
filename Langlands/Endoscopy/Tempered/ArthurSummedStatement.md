# The restricted summed comparison of Arthur §6.4

Module: `Langlands.Endoscopy.Tempered.ArthurSummedStatement`.
Main declaration: `Langlands.Endoscopy.Tempered.ArthurSummedStatement`.

## Source

J. Arthur, *The Endoscopic Classification of Representations. Orthogonal and
Symplectic Groups*, AMS Colloquium Publications 61, 2013.

In §6.4 (pp. 330–331) a local generic parameter `φ` in one of three critical cases is
attached to a global generic pair `(Ġ, φ̇)`: the elliptic case (6.4.1), the local form
of (5.2.4), and the two exceptional families (4.5.11), (4.5.12). In all three cases
Arthur uses an identity (6.4.2)

`∑_x (ḟ'_Ġ(φ̇, ẋ) − ḟ_Ġ(φ̇, ẋ)) = 0,   ḟ ∈ H̃(Ġ),`

where `x ↦ ẋ` is the isomorphism of local onto global components, and derives it
"from Lemmas 5.4.3 and 5.4.4 in the case (6.4.1), and Corollary 4.5.2 (together with
the assertion of Lemma 5.4.4) in the cases (4.5.11) and (4.5.12)". The display (6.4.2)
is printed with `x ∈ S_φ,ell`; in the exceptional cases the identity that Corollary
4.5.2 supplies, (4.5.16), is a sum over all of `𝒮_ψ`, and this file uses that full sum
there.

## Data

The component-indexed terms of a global pair are `ComponentTerms` (module
`Langlands.Endoscopy.Tempered.ComponentSum`): the component group `𝒮_ψ`, its elliptic
set `𝒮_ψ,ell`, the sign character `ε^G_ψ`, the element `s_ψ`, and the linear forms
`f_G(ψ, x)` and `f'_G(ψ, x)`. `ComponentTerms.signedSum T f` is
`∑_{x ∈ T} ε^G_ψ(x) (f'_G(ψ, s_ψ x) − f_G(ψ, x))`.

The vanishing argument of Lemmas 5.4.3 and 5.4.4 uses the structures of the module
`Langlands.Endoscopy.Tempered.SupplementaryVanishing`:

- `SpectralSide C`: a type of compatible families `{f* ∈ H̃(G*)}` (5.2.6), the function
  `member F ∈ H̃(G)` of a family, and finitely many pieces `piece i F`, each standing for
  a nonnegative combination of irreducible characters; `lhs F` is their sum and
  `Embeds` says every `f ∈ H̃(G)` is `member F` for some family;
- `PlaceExpansion C`: the local data at a place `v` (the decomposition `f = f_v f^v`,
  the local and away-from-`v` factors of `f_G(ψ, x)` and `f'_G(ψ, x)`, the basis
  `T(G_v)` with the linear forms `f_v ↦ f_{v,G}(τ_v)`, the local `R`-group `R_{ψ_v}`
  with the map `x ↦ r_v(x)`, the packet `Π̃_{ψ_v}(M_v)`, the triples
  `(M_v, π_v, r)` and the coefficients `a(π_v, x_v)`, `a'(π_v, x_v)`), with the
  conditions `Factorizes` ((4.2.4)–(4.2.5)), `Expands` ((5.4.8)–(5.4.9)),
  `TrivialOnlyAtOne` (a triple with `r ≠ 1` is not of the form `(M_v, σ_v, 1)`) and
  `Regular E` (every `x ∈ E` has `r_v(x) ≠ 1`);
- `SpectralSide.SupplementaryVanishing L P`: the conclusion of Corollary 3.5.3 at the
  place of `P` for the pieces of `L` — if on every family with decomposable function
  `f_v f^v` the left side equals `∑_{τ_v ∈ U} d(τ_v, f^v) f_{v,G}(τ_v)` with `d`
  vanishing on classes `(M_v, σ_v, 1)`, then every piece and every `d(τ_v, f^v)`
  vanish.

The structures of this module:

- `ArthurSummed.EllipticPair`: a generic pair `(G, ψ)`, `ψ ∈ F̃²_ell(G)` of the shape
  (5.2.4), `ψ = 2ψ₁ ⊞ ⋯ ⊞ 2ψ_q ⊞ ψ_{q+1} ⊞ ⋯ ⊞ ψ_r`, `1 ≤ q ≤ r`, with the degree
  restriction `1 < r` of Lemma 5.2.1. Inputs:
  - `generic : C.Generic`: `s_ψ = 1` and `ε^G_ψ = 1`, the reductions Arthur uses in the
    proof of Lemma 5.4.3 because `ψ` is generic;
  - a spectral side `L` whose pieces are the terms `ι̃(N, G*) tr R*_disc,ψ(f*)`,
    `G* ∈ Ẽ_sim(N)`, of (5.2.7), with `embeds`;
  - Lemma 5.2.1: `L.lhs F = c · signedSum 𝒮_ψ,ell (member F)` with `c > 0`
    (`lhs_eq`, `c_pos`);
  - a place `v` (`place`) satisfying (5.4.1)(c) for `𝒮_ψ,ell` (`regular`), with
    `factorizes`, `expands`, `trivialOnlyAtOne`;
  - Corollary 3.5.3 at `v` (`vanishing`).

- `ArthurSummed.DoubledPair`: the generic case `q = r = 1`, `ψ = 2ψ₁`,
  `𝒮_ψ = O(2, ℂ)` (5.2.10), whose elliptic set is one component `x₁` (`ell_eq`),
  together with the second datum `G^∨ ∈ Ẽ_sim(N)` with `S^∨_ψ = Sp(2, ℂ)`; its
  component-indexed terms `Cv` have a single component `x₁^∨` (`univ_eq`). Inputs:
  - `generic`, a spectral side `L` with `embeds`, and `memberV`, the function `f^∨` on
    `G^∨` of a compatible family, with every `f^∨ ∈ H̃(G^∨)` occurring
    (`memberV_surjective`);
  - the linear form `levi : f^∨ ↦ (f^∨)^M(ψ₁)` for the Levi subgroup `M ≅ GL(N/2)`, and
    `f'_{G^∨}(ψ, x₁^∨) = (f^∨)^M(ψ₁)` (`endo_eq_levi`): the stable linear form of
    `(G^∨, ψ)` at its only component, which Arthur's definitions (4.2.5)′ and (2.2.6)
    express through `M` as on p. 209;
  - the pieces of `L` are the terms of (5.2.11) together with one piece `companion`
    equal to (5.2.12), `(1/8)((f^∨)^M(ψ₁) − f^∨_{G^∨}(ψ, x₁))` (`companion_eq`); Arthur
    shows in the proof of Lemma 5.4.4 that it equals (5.4.11), a nonnegative integral
    combination of irreducible characters, so that the sum of (5.2.11) and (5.2.12)
    has the form (3.5.1);
  - Lemma 5.2.2: (5.2.11) + (5.2.12) = (5.2.13), that is
    `L.lhs F = (1/8)(f'_G(ψ, s_ψ x₁) − f_G(ψ, x₁))` (`lhs_eq`);
  - a place `v` satisfying (5.4.1)(c) for `x₁` (`regular`), with `factorizes`,
    `expands`, `trivialOnlyAtOne`, and Corollary 3.5.3 at `v` (`vanishing`).

  Arthur remarks in §6.4 that the companion pair `(Ġ^∨, φ̇)` belongs to the case
  (4.5.11) and is covered by the vanishing of (5.2.12) in Lemma 5.4.4; accordingly the
  companion is treated with its full component sum.

- `ArthurSummed.ExceptionalPair`: a pair `(G, ψ)` in one of the exceptional families
  (4.5.11), `ψ = 2ψ₁ ⊞ ψ₂ ⊞ ⋯ ⊞ ψ_r`, or (4.5.12), `ψ = 3ψ₁ ⊞ ψ₂ ⊞ ⋯ ⊞ ψ_r`, of
  Proposition 4.5.1. Inputs:
  - the linear forms `tr R^G_disc,ψ` and `0S^G_disc,ψ` on `H̃(G)`;
  - the constant `C_ψ > 0` of (4.3.5) and the coefficient `i_ψ(x)`, the same nonzero
    number for every `x ∈ 𝒮_ψ` (Arthur computes `i_ψ(x) = −1/4` in case (4.5.11), from
    `|W⁰_ψ| = 2`, `|det(w_x − 1)| = 2`, `s⁰_ψ(w_x) = −1`, and states that the comparison for
    (4.5.12) is otherwise identical);
  - the expansion (4.5.13):
    `0S^G_disc,ψ(f) − tr R^G_disc,ψ(f) = C_ψ ∑_{x ∈ 𝒮_ψ} i_ψ(x) ε^G_ψ(x)(f_G(ψ, x) − f'_G(ψ, s_ψ x))`,
    with the operator term first (`zeroS_sub_trR`);
  - the vanishing `tr R^G_disc,ψ(f) = 0 = 0S^G_disc,ψ(f)` established at the end of the
    proof of Proposition 4.5.1 (`trR_eq_zero`, `zeroS_eq_zero`).

## Statement

`ComponentTerms.SummedOn C T` (module `Langlands.Endoscopy.Tempered.ComponentLocalization`)
says, for component-indexed terms `C` and a set `T` of components:

1. `signedSum T f = 0` for every `f ∈ H̃(G)`;
2. if `C.Generic` (`s_ψ = 1` and `ε^G_ψ = 1`), then
   `∑_{x ∈ T} (f'_G(ψ, x) − f_G(ψ, x)) = 0`, the form (6.4.2) with the endoscopic
   term first;
3. for every restricted comparison `D : RestrictedComparison X F` with `X` finite, if
   `C.Generic` and `D` is localized at `T` (`ComponentTerms.Localization C T D`: a
   bijection `X ≃ T`, a map from `D.Z` to global test functions, and the equalities of
   the two terms of `D` with `f_G(ψ, ẋ)` and `f'_G(ψ, ẋ)`), then `D.Summed`.

`ArthurSummedStatement` asserts

- `SummedOn P.C P.C.ell` for every `EllipticPair` (the case (6.4.1) with `r > 1`;
  item 1 is the vanishing of (5.2.8));
- `SummedOn P.C P.C.ell` and `SummedOn P.Cv univ` for every `DoubledPair` (the case
  `q = r = 1`; item 1 is the vanishing of (5.2.13), and the companion `(G^∨, ψ)` is
  summed over its full, one-element, component group, item 1 there being the
  vanishing of (5.2.12));
- `SummedOn P.C univ` for every `ExceptionalPair` (item 1 is (4.5.16) of Corollary
  4.5.2, over all of `𝒮_ψ`).

Its universe parameters are, in order: `uS uH` (the pair `(G, ψ)`), `uS' uH'` (the
companion `(G^∨, ψ)`), `uM uJ` (families and pieces of the spectral side),
`uV uW uB uR uQ` (local functions at `v`, functions away from `v`, the basis `T(G_v)`,
the `R`-group, the packet), and `uX uF uT uI uP uK uA uZ` (the restricted comparisons
quantified in `SummedOn`).

## Retained hypotheses and what they leave open

For the elliptic cases the structures take as hypotheses the identities of Lemmas
5.2.1 and 5.2.2, the inputs that Arthur's proofs of Lemmas 5.4.3 and 5.4.4 assemble
at the place `v` (factorization, expansions in `T(G_v)`, condition (5.4.1)(c), the
identification of triples `(M_v, π_v, 1)`), and the conclusion of Corollary 3.5.3 for
the resulting spectral side; the vanishing of (5.2.8), (5.2.13) and (5.2.12) is then
derived, not assumed. For the exceptional families they take the identity (4.5.13)
and the vanishing at the end of the proof of Proposition 4.5.1. Also assumed: the
positivity of `c` and `C_ψ`, the nonvanishing of `i_ψ`, that every function on `G`
(and on `G^∨`) belongs to a compatible family, the genericity reductions
`s_ψ = 1`, `ε^G_ψ = 1` for the elliptic pairs, and the reduction
`f'_{G^∨}(ψ, x₁^∨) = (f^∨)^M(ψ₁)`. The nonnegativity of the pieces of a spectral side
is not a field: it enters only through the hypothesis that Corollary 3.5.3 holds for
them. The linear forms themselves (discrete spectra, intertwining operators, stable
linear forms) are not constructed; the shapes (5.2.4), (5.2.10), (4.5.11), (4.5.12)
are recorded only through the parameters `q`, `r`, the one-element sets `ell_eq`,
`univ_eq`, and the documentation. The choice of the global pair `(Ġ, φ̇)`, the general
stabilization, and the passage from global to pure local test functions are not part
of this file.
