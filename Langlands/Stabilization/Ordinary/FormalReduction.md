# Formal reductions for the ordinary stabilization

Module `Langlands.Stabilization.Ordinary.FormalReduction`.

Sources:
- J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1 (2002), cited as [I]: §3 and §§6, 7, 10;
- J. Arthur, *A stable trace formula III. Proof of the main theorems*, Ann. of Math. 158 (2003), cited as [III]: §§2, 9.

## What this file is

This file is a formal reduction. It records the algebraic part of Arthur's
construction of the endoscopic and stable linear forms, and the term-by-term
cancellations that end his induction. All of it is stated for abstract linear forms
on abstract test spaces, so the file does not state Arthur's global theorems. Those
theorems concern the actual objects of the trace formula and of endoscopy. These
are the discrete parts `I_disc,t` and `I_t`, the weighted characters, the set
`E_ell(G,V)` of elliptic endoscopic data, the transfer `f ↦ f'` and the coefficients
`ι(G,G')`. A statement about them follows from the lemmas here once the fields are
instantiated with those objects and the hypotheses are proved for them.

## The construction ([I] (6.2), (7.5), (7.6), (7.11), (7.12), (10.1), (10.14))

Each endoscopic linear form of [I] comes from a linear form `I` on `G` by the
same formula:

`I^E(f) = ∑_{G' ∈ E⁰_ell(G,V)} ι(G,G') Ŝ'(f') + ε(G) S^G(f)`.

Here:
- `ε(G) = 1` if `G` is quasisplit, and `ε(G) = 0` otherwise;
- `E⁰_ell(G,V)` is `E_ell(G,V)` with the datum `G*` removed when `G` is quasisplit.
  When `G` is not quasisplit, `E⁰_ell(G,V) = E_ell(G,V)`, so the quasisplit inner form
  `G*` still contributes the term `ι(G,G*) Ŝ*(f*)`;
- `Ŝ'` is the stable form of the endoscopic group, already defined by induction;
- for quasisplit `G`, `S^G` is defined by requiring `I^E(f) = I(f)`.

Examples of `I` in [I]:
- the elliptic and orbital parts, (7.5)–(7.6);
- the discrete parts `I_t,disc`, (7.11);
- the unitary parts `I_t,unit`, (7.12);
- the full form `I`, (10.1);
- its `t`-components `I_t`, (10.14);
- the weighted forms `I_M(γ, f)`, (6.2)–(6.3).

Lean declarations: the structure is in namespace `Langlands.Stabilization.Ordinary`,
and the rest of this section is in `Langlands.Stabilization.Ordinary.TransferSystem`.

- `TransferSystem`: the data of one group `G` at a finite set `V` of valuations. Its fields:
  - `Test`: the test space `H(G,V,ζ)`;
  - `Datum`: the finite set `E_ell(G,V)`;
  - `coeff`: the coefficients `ι(G,G')`;
  - `EndTest e`: the test space of the endoscopic group of each datum `e`;
  - `Match e f f'`: the relation "`f'` is a transfer of `f`";
  - `self`: the datum `G*`, present exactly when `G` is quasisplit.

  Transfer is a relation, not a map, because a transfer is determined only by its
  stable orbital integrals. The field `self` encodes `ε(G)`. When `G` is not
  quasisplit, `self = none`, but the datum of `G*` is still an element of `Datum`
  and lies in `proper`. The fields are only those that the lemmas below use. The
  forms `Test → ℂ` are arbitrary functions here; linearity belongs to the actual
  forms that instantiate them.
- `HasTransfer`: every test has a transfer to every datum.
- `TransferInvariant e S`: the form `S` takes one value on all transfers of a given
  test. This is the property of a stable form that makes `Ŝ'(f')` depend only on `f`.
- `transferValue hT S' e f`: the value `Ŝ'(f')` of `S' e` at a chosen transfer of `f`.
  `transferValue_eq` shows that, for a transfer-invariant form, any transfer gives
  the same value.
- `proper`: the set `E⁰_ell(G,V)`.
- `endoscopicSum`: the sum `∑_{G' ∈ E⁰_ell(G,V)} ι(G,G') Ŝ'(f')`.
- `stableForm I hT S'`: Arthur's inductive definition
  `S^G(f) = I(f) − ∑_{G' ∈ E⁰_ell(G,V)} ι(G,G') Ŝ'(f')`. It is used when `G` is
  quasisplit. It is the inductive definition itself; no property of `S^G` is assumed.
- `endoscopicForm I hT S'`: the form `I^E` above.
- `endoscopicForm_of_self_eq_some`: for quasisplit `G`, `I^E = I` by definition.
  [I] notes this at each occurrence of the construction.
- `endoscopicForm_of_self_eq_none`: for `G` not quasisplit, `I^E` is the sum over
  all of `E_ell(G,V)`.
- `stabilization`: if `I^E = I`, then `I(f)` equals the sum over `E⁰_ell(G,V)` plus
  `ε(G) S^G(f)`. Instantiated with `I = I_disc,t`, this is the shape of the
  stabilization of the discrete part. Its hypothesis is then the identity
  `I^E_t,disc = I_t,disc`, which [III] §9 derives from (9.1). That identity holds by
  definition when `G` is quasisplit.

## Expansions in `t`

The spectral forms of [I] are sums of components indexed by a nonnegative real
number `t`: `I(f) = ∑_t I_t(f)` ([I] Proposition 3.1), and likewise for the stable
forms of the endoscopic groups. The lemmas below show that the construction
commutes with these sums. Each takes two hypotheses: every endoscopic form `S' e`
is the sum of its components `S't e t`, and `I` is the sum of the `I_t`. The
components use the same chosen transfer `f'` for every `t`.

- `endoscopicSum_hasSum`: the sum over `E⁰_ell(G,V)` is the sum of its
  `t`-components.
- `stableForm_hasSum`: `S^G(f) = ∑_t S^G_t(f)`.
- `endoscopicForm_hasSum`: `I^E(f) = ∑_t I^E_t(f)`. This is the computation in the
  proof of [I] Proposition 10.5, p. 142.

The sums are `HasSum` over the index `t ∈ ℝ`. A family of complex numbers that is
summable in this sense is absolutely summable (`summable_norm_iff` in finite
dimension). So these sums are absolutely convergent, as Arthur's are. The global
multiplier estimate [I] (3.3) is an analytic property of the actual forms, and this
file does not treat it.

## Sums over level sets of the imaginary part

[III] p. 129 writes the `t`-components as sums over infinitesimal characters:
`I_t,disc(f) = ∑_{‖Im ν‖ = t} I_ν,disc(f)`.

- `atRadius radius J t f`: the sum `∑'_{ν : radius ν = t} J ν f`.
- `atRadius_congr`: equal summands on the level set give equal sums.
- `atRadius_eq_zero`: vanishing summands on the level set give a vanishing sum.

These pass from the identities (9.1) and (9.2) of [III], one for each `ν`, to the
vanishing of the `t`-sums on the right-hand sides of (2.4) and (2.5). They need no
summability hypothesis, because they compare sums term by term.

## Cancellation of proper Levi terms ([III] §2)

`sub_eq_sub_of_terms` covers the following situation:
- `I = I_disc + ∑_M w_M T_M` and `I^E = I^E_disc + ∑_M w_M T^E_M`, over the same
  finite set of proper Levi subgroups `M`;
- `T^E_M = T_M` for every such `M`.

It concludes `I^E − I = I^E_disc − I_disc`. This is the final step of the
reduction of `I^E_t − I_t` to `I^E_t,disc − I_t,disc` in the proof of [III]
Proposition 2.2. There the equalities `T^E_M = T_M` come from the induction
hypotheses on proper Levi subgroups and from the local theorems.

## Term-by-term cancellation of coefficients ([III] §9)

- `IndependentOn χ U`: the linear forms `χ π` are independent on the set of tests `U`.
  Any coefficient family `c` whose pairings `∑'_π c(π) χ_π(f)` are summable and
  vanish for every `f ∈ U` is zero. The condition quantifies over all such
  coefficient families, not only finitely supported ones. It is therefore stronger
  than ordinary linear independence of the forms `χ π` restricted to `U`, and does
  not follow from it when the index set is infinite.
- `coeff_eq_of_independentOn`: two coefficient families with equal summable
  expansions against forms independent on `U` are equal. In [III] pp. 130 and
  131–132 this argument gives:
  - `a^{G,E}_ell(γ̇_S) = a^G_ell(γ̇_S)` (Global Theorem 1(a)), with `χ` the forms
    `ḟ_S ↦ ḟ_{S,G}(z γ̇_S)`;
  - `a^{G,E}_disc(π̇) = a^G_disc(π̇)` (Global Theorem 2(a)), with `χ` the characters
    `ḟ ↦ ḟ_G(π̇)`.
- `coeff_eq_zero_of_independentOn`: suppose a vanishing summable expansion
  `∑'_π b(π) χ_π(f)` has `χ_π = 0` on `U` for `π` outside a set `C`, and the forms
  indexed by `C` are independent on `U`. Then `b = 0` on `C`. In [III] pp. 130–131
  and 132 this argument gives:
  - `b^G_ell(δ̇_S) = 0` (Global Theorem 1(b));
  - `b^G_disc(φ̇) = 0` (Global Theorem 2(b)).

  Here `U` is the space of unstable tests, and `C` is the complement of the image of
  `G` in the endoscopic index set. The stable forms `f^E_G` vanish on unstable
  tests at the points of that image.

The independence of the characters and of the orbital integrals is a hypothesis of
these lemmas. This file does not prove it for any family. In [III] pp. 130–131 the
index is a pair of a central element `z` and a unipotent class, and the set of
central elements `z` is infinite. An application there needs either a localization argument that
reduces to finitely many coefficients at each fixed `z`, or a direct proof of the
summable independence; linear independence of the orbital integrals alone does not
give `IndependentOn`.
