# Independence of the torsion Swan conductor from the completion choice

`TorsionCompletionSwanIndependenceStatement` in
[`TorsionEulerPoincareInputs`](TorsionEulerPoincareInputs.md) has two parts at a closed point `z`
of a smooth curve `X` over a finite field `k`:

- there is a `PointCompletionChoice` at `z` (an affine open `W ∋ z`, a maximal ideal `Q` of the
  integral closure of `Γ(X, W)` in `K(X)^sep` above `z`, and a `PlaceCompletionDatum` at `Q`, all
  defined in [`EulerPoincare`](EulerPoincare.md));
- `torsionCompletionSwan Λ F c.datum` is the same for all such choices `c`.

Two choices can differ in the neighbourhood `W`, in the place `Q` and in the completion datum
at `Q`. This module separates the comparison at a fixed place, which
[`PlaceCompletionDatumComparison`](PlaceCompletionDatumComparison.md) proves, from the
comparison across places. It states the second as a proposition, which it does not prove, and
derives the independence statement from it and the existence of completion choices, in the form
of `PointCompletionChoiceExistenceStatement` from [`LocalTermsInputs`](LocalTermsInputs.md).

## Statements

Curve facts, for an integral scheme `X` with a morphism `f : X → Spec k` smooth of relative
dimension one over a field `k`:

- `isDedekindDomain_of_isAffineOpen_of_smooth`: for a nonempty affine open `W`, `Γ(X, W)` is a
  Dedekind domain.
- `primeIdealOf_ne_bot_of_isClosed`: for a nonempty affine open `W` and a point `x ∈ W` that is
  closed in `X`, the prime ideal of `x` in `Γ(X, W)` is nonzero.

For a curve over a finite field, `X : Over (Spec k)` with `X.hom` smooth of relative dimension
one and locally of finite type and `X.left` integral, a point `z` with finite residue field (an
element of `X.left.finitePoints`), and a completion choice `c` at `z`:

- `PointCompletionChoice.exists_ne_zero_mem`: some nonzero `r ∈ Γ(X, c.W)` has its image in the
  integral closure in `c.Q`.
- `PointCompletionChoice.torsionCompletionSwan_eq`: for every completion datum `D` at the place
  `(c.W, c.Q)`, every nonempty open `U`, every field `Λ` and every étale sheaf `F` of
  `Λ`-modules on `U`, `torsionCompletionSwan Λ F D = torsionCompletionSwan Λ F c.datum`.

The proposition stated here:

- `TorsionCompletionSwanTransportStatement`: let `k` be a finite field and `X` a curve over `k`
  that is smooth of relative dimension one, locally of finite type, separated and quasi-compact,
  with `X.left` integral. Let `z` be a point of `X` with finite residue field (a closed point)
  and `c`, `c'` two completion choices at `z`. Then there is a completion datum `D` at the place
  `(c'.W, c'.Q)` of `c'` with `torsionCompletionSwan Λ F D = torsionCompletionSwan Λ F c.datum`
  for every nonempty open `U ⊆ X`, every field `Λ` (in universe `u + 1`) and every étale sheaf
  `F` of `ModuleCat Λ` on `U`. The datum `D` depends only on `c` and `c'`, not on `U`, `Λ` or `F`.

The reductions:

- `torsionCompletionSwanIndependenceStatement_of_transport`: if every closed point of every such
  curve has a completion choice, then `TorsionCompletionSwanTransportStatement` implies
  `TorsionCompletionSwanIndependenceStatement`.
- `nonempty_pointCompletionChoice_of_existence`: `PointCompletionChoiceExistenceStatement`
  gives a completion choice at every closed point of every such curve. That statement is
  quantified over an auxiliary prime `ℓ` different from the characteristic of `k`, which does not
  enter `PointCompletionChoice`.
- `torsionCompletionSwanIndependenceStatement_of_existence_of_transport`:
  `PointCompletionChoiceExistenceStatement` and `TorsionCompletionSwanTransportStatement` imply
  `TorsionCompletionSwanIndependenceStatement`.

## Mathematical content of the transport statement

The places above `z` are the centres, on the integral closures of `Γ(X, W)` for the affine
neighbourhoods `W` of `z`, of the valuations of `K(X)^sep` that extend the discrete valuation of
`K(X)` at `z`. For a finite Galois extension `L / K(X)`, `Gal(L / K(X))` acts transitively on
the primes of the integral closure above the prime of `z` (Serre, *Local Fields*, I §7,
Proposition 19, p. 20); passing to the limit over finite Galois subextensions, some
`τ ∈ Gal(K(X)^sep / K(X))` carries the valuation of the place of `c` to the valuation of the place of `c'`.
Transporting `c.datum` along `τ` gives a completion datum `D` at the place of `c'`, whose
Galois isomorphism is that of `c.datum` followed by conjugation by `τ`. The local Galois module
of `F` at a place is the fibre of `F` at the geometric generic point, with the action of the
decomposition group. `τ` identifies the local Galois modules at the two places, compatibly with
conjugation by `τ` on the decomposition groups. So `τ` maps the fixed points of the image of each
upper ramification group `G^v` under `c.datum` bijectively onto the fixed points of its image
under `D`, and the two integrals defining `torsionCompletionSwan` agree for every field `Λ`
(including the cases where `Λ` or the stalk is infinite and the integrand is `0`).

Different neighbourhoods `W` and `W'` of `z` give integral closures `B ⊆ K(X)^sep` and
`B' ⊆ K(X)^sep`. A valuation of `K(X)^sep` extending that of `z` is at most `1` on both,
because `Γ(X, W)` and `Γ(X, W')` lie in the local ring at `z` and valuation rings are integrally
closed. Its centres on `B` and `B'` have the same stabilizer in `Gal(K(X)^sep / K(X))`, so they
have the same decomposition field.

## Proofs

- **Dedekind.** The smooth morphism `f` makes `X` locally noetherian
  (`LocallyOfFiniteType.isLocallyNoetherian`) of dimension at most `1`
  (`topologicalKrullDim_le_of_smoothOfRelativeDimension`), with integrally closed local rings
  (`isIntegrallyClosed_stalk_of_smooth`). `Γ(X, W)` has the dimension of the subspace `W`
  (`IsAffineOpen.topologicalKrullDim_eq`), which is at most that of `X`
  (`topologicalKrullDim_subspace_le`). weil-conjectures'
  `isDedekindDomain_of_isAffineOpen_of_isIntegrallyClosed_stalk` concludes.
- **Nonzero prime.** The local ring at `x` is the localization of `Γ(X, W)` at the prime `p` of
  `x` (`IsAffineOpen.isLocalization_stalk`), so its Krull dimension is the height of `p`
  (`IsLocalization.AtPrime.ringKrullDim_eq_height`). At a closed point that dimension is `1`
  (`ringKrullDim_stalk_eq_one_of_smoothOfRelativeDimension_one`), and a prime of height `1` in a
  domain is nonzero (`Ideal.ne_bot_of_height_eq_one`).
- **`PointCompletionChoice.exists_ne_zero_mem`.** Over a finite field the points with finite
  residue field are the closed points (`Scheme.Hom.finitePoints_eq_closedPoints`). Pick a
  nonzero `r` in the prime of `z`; its image lies in `c.Q` because `c.Q` contracts to that prime
  (`c.comap_eq`).
- **`PointCompletionChoice.torsionCompletionSwan_eq`.** Apply `torsionCompletionSwan_eq_of_datum`
  to `D` and `c.datum`. Its hypotheses: `Γ(X, c.W)` is Dedekind; its fraction field is `K(X)`
  (Mathlib's `functionField_isFractionRing_of_isAffineOpen`); `c.Q` is prime, being maximal;
  and `r` comes from `PointCompletionChoice.exists_ne_zero_mem`.
- **`torsionCompletionSwanIndependenceStatement_of_transport`.** Existence is the hypothesis.
  For two choices `c` and `c'`, the transport statement gives `D` at the place of `c'` with the
  Swan conductor of `c.datum`. `PointCompletionChoice.torsionCompletionSwan_eq` for `c'`
  identifies the Swan conductor of `D` with that of `c'.datum`.
- **`nonempty_pointCompletionChoice_of_existence`.** Apply the existence statement with `ℓ = 3`
  when `ringChar k = 2` and with `ℓ = 2` otherwise.
- **`torsionCompletionSwanIndependenceStatement_of_existence_of_transport`.** Combine the two
  previous items.

`#print axioms torsionCompletionSwanIndependenceStatement_of_existence_of_transport` lists only
`propext`, `Classical.choice` and `Quot.sound`.

## Sources

- J.-P. Serre, *Local Fields*, Graduate Texts in Mathematics 67, Springer (1979): I §7,
  Proposition 19, p. 20 (the Galois group acts transitively on the primes above a given prime);
  II §3, Theorem 1 and Corollary 4, pp. 30–31 (completions and decomposition groups); IV §3
  (upper numbering).
