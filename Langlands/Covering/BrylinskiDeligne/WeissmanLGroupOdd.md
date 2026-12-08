# Weissman's L-group for odd degree is untwisted

The module `Langlands.Covering.BrylinskiDeligne.WeissmanLGroupOdd` proves that for a
Brylinski–Deligne cover of odd degree \(n\), Weissman's twisting datum is trivial. Hence the
coordinate algebra of his L-group over \(E = F^\times/F^{\times n}\)
(`WeissmanLGroupCoordinates`, from `Langlands.Covering.BrylinskiDeligne.WeissmanLGroup`) has the
untwisted product, comultiplication and antipode of functions \(E \to \mathcal{O}(G^\vee)\), that
is, of \(\mathcal{O}(E) \otimes \mathcal{O}(G^\vee)\). The first part, about an arbitrary central
double twist with trivial datum, is in the namespace `Langlands.RingTheory.GroupAlgebraComodule`.
The second part, about the Brylinski–Deligne cover, is in `Langlands.Covering.BrylinskiDeligne`.

## Double twists with trivial datum

Let \(R\), \(M\), \(H\), \(r : H \to R[M]\), a group \(E\) and `D : DoubleTwistDatum R M E` be as in
`Langlands.RingTheory.Coalgebra.GroupAlgebraDoubleTwist`. No centrality of \(r\) is assumed.

The module defines one predicate. `DoubleTwistDatum.IsTrivial D` holds when both twists of
\(D = (\sigma, \tau)\) are trivial: \(\sigma_m(e_1, e_2) = 1\) for all \(m, e_1, e_2\) and
\(\tau_e(a, b) = 1\) for all \(e, a, b\). This needs only an additive monoid \(M\) and a group
\(E\), as `DoubleTwistDatum` does. All the other declarations of the module are theorems:

- `evalFibre_mul_of_τ_eq_one`: if \(\tau_e(a, b) = 1\) for all \(e, a, b\), then
  \((F G)(e) = F(e)\, G(e)\).
- `doubleTwistComul_of_σ_eq_one` (finite \(E\) with decidable equality): if
  \(\sigma_m(e_1, e_2) = 1\) for all \(m, e_1, e_2\), then
  \[
  \Delta F = \sum_{e_1, e_2 \in E} (\iota_{e_1} \otimes \iota_{e_2})\,\Delta_H\bigl(F(e_1 e_2)\bigr),
  \]
  with \(\iota_e\) = `ofFibre r D e`.
- `evalFibre_doubleTwistAntipode_of_trivial` (finite \(E\) with decidable equality): if both
  twists are trivial, the antipode is \(S(F)(e) = S_H(F(e^{-1}))\).

These are the product, comultiplication and antipode of the tensor product of the Hopf algebra
of functions on \(E\) with \(H\), written on functions \(E \to H\).

## The Brylinski–Deligne datum for odd degree

For a split pinning `P` and a Weyl-invariant quadratic form `Q`:

- `two_mul_congruenceQuadraticClass` (any \(n\)): for \(y \in Y_{Q,n}\),
  \(2\,(Q(y) \bmod n) = 0\) in \(\mathbb{Z}/n\). The reason is \(2Q(y) = B_Q(y, y)\), which lies in \(n\mathbb{Z}\) by the
  definition of \(Y_{Q,n}\).
- `weissmanQuadraticClass_eq_zero_of_not_even` (\(n \neq 0\)): for \(n\) odd, the class \(q\) of \(Q\) modulo
  \(n\) on \(Y_{Q,n}/Y^{sc}_{Q,n}\) (`weissmanQuadraticClass`) is \(0\), because \(2\) is a unit
  in \(\mathbb{Z}/n\).

Over a \(p\)-adic field \(F\) with `hζ`, a character `χ : rootsOfUnity n F.Carrier →* kˣ` and a
fair bisector `D`, write \(h(e_1, e_2) = \chi((e_1, e_2)_n)\) for the pairing `unitsHilbertPairing F n hζ χ` of
`WeissmanTwistData`, where \((\cdot, \cdot)_n\) is the \(n\)-th Hilbert symbol on \(E\), with
values in \(\mu_n(F)\):

- `weissmanTwistDatum_σ_eq_one_of_not_even`: for \(n\) odd,
  \(\sigma_m(e_1, e_2) = h(e_1, e_2)^{q(m)} = 1\), since \(q = 0\).
- `weissmanTwistDatum_τ_eq_one_of_not_even`: for \(n\) odd,
  \(\tau_e(a, b) = h(e, e)^{c(a, b)} = 1\), since `weissmanBisectorClass` is \(0\) for \(n\) odd.
- `weissmanTwistDatum_isTrivial_of_not_even`: for \(n\) odd, `weissmanTwistDatum` satisfies
  `DoubleTwistDatum.IsTrivial`.

For a field \(k\) and \(n\) odd, with the chosen finite and decidable structures on \(E\) of
`WeissmanLGroup`:

- `weissmanLGroupCoordinates_evalFibre_mul_of_not_even`: the product of
  `WeissmanLGroupCoordinates` is the pointwise product of functions \(E \to \mathcal{O}(G^\vee)\);
- `weissmanLGroupCoordinates_comul_of_not_even`: its comultiplication is the untwisted one
  displayed above;
- `weissmanLGroupCoordinates_antipode_of_not_even`: its antipode is
  \(A \mapsto (e \mapsto S(A(e^{-1})))\).

## Relation to the literature

Weissman (M. H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math.
696 (2014), §3.7, p. 117) observes that for odd \(n\) both twists \(\sigma\) and \(\tau\) are
trivial. So \(\mathcal{O}({}^L\tilde G^\vee) = \mathcal{O}(\Gamma) \otimes \mathcal{O}(\tilde
G^\vee)\), and the L-group is the naive L-group \(\Gamma \times \tilde G^\vee\). This module proves
the corresponding statement for the L-group over \(E\) of `WeissmanLGroup`, at the level of the
product, comultiplication and antipode of its coordinate algebra.

In that form, \(\sigma\) is trivial because \(q = 0\), and \(\tau\) is trivial because the
bisector class is \(0\) for odd \(n\). The bisector class is defined as \(0\) for odd \(n\); that
this changes nothing is the triviality of the sign character \(\varepsilon(e) = h(e, e)\) for odd
\(n\) (`unitsHilbertSign_eq_one_of_not_even` in `WeissmanTwistData`): Weissman's second twist
\(h(e, e)^{C(y_1, y_2)}\) is trivial for odd \(n\) whatever the bisector \(C\). The isomorphism
of group schemes with \(E \times G^\vee\) is not constructed here.

## Proofs

- `evalFibre_mul_of_τ_eq_one` rewrites the cocycle \(\tau_e\) to the constant \(1\) and applies
  `twistMul_one_cocycle`.
- `doubleTwistComul_of_σ_eq_one` compares the double sums termwise and replaces the weight scaling
  by \(\sigma_m(e_1, e_2) = 1\) with the identity (`weightScale_one`).
- `evalFibre_doubleTwistAntipode_of_trivial` computes `antipodeScalar` as \((1 \cdot 1)^{-1} = 1\).
  It keeps the summand \(e\) of the antipode (`Finset.sum_eq_single`, `evalFibre_ofFibre_of_ne`)
  and uses `weightScale_one`.
- `two_mul_congruenceQuadraticClass`: the defining divisibility of \(Y_{Q,n}\) at \((y, y)\),
  rewritten with `QuadraticMap.polar_self`, gives \(n \mid Q(y) + Q(y)\). Casting to
  \(\mathbb{Z}/n\) concludes (`ZMod.intCast_zmod_eq_zero_iff_dvd`).
- `weissmanQuadraticClass_eq_zero_of_not_even`: \(2\) is a unit modulo an odd \(n\)
  (`Nat.coprime_two_left`, `ZMod.unitOfCoprime`). Every class lifts to \(Y_{Q,n}\)
  (`modifiedDualCentreQuotient_surjective`), and `IsUnit.mul_right_eq_zero` applies.
- The statements about `weissmanTwistDatum` rewrite with `weissmanTwistDatum_σ`/`_τ`,
  `weissmanQuadraticClass_eq_zero_of_not_even` and `weissmanBisectorClass_of_not_even`, then use
  `ZMod.val_zero` and `pow_zero`. `weissmanTwistDatum_isTrivial_of_not_even` pairs the two
  results. The statements about `WeissmanLGroupCoordinates` apply the generic results to them.
