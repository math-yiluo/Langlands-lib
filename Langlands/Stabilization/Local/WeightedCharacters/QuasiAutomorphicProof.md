# Continuation on the inductive closure of the discrete characters

`quasiAutomorphicContinuation` proves `QuasiAutomorphicContinuationStatement`
of the module `QuasiAutomorphic`. The induction follows the definition in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
X.4.1, p. 1176 and the conclusion of the proof of the proposition on
p. 1177. The automorphic continuation and the equivariant identifications
of the translated centralizers are hypotheses of the statement: the
continuation for every family satisfying `Occurs`, and
`SphericalSystem.Compatible` for the family `D` of tests.

## Choice of representatives

The lemma `stable` shows that conjugation by the first component of an
element of the L-group `R.group` preserves the weight space
`AdjointTest.space`. On the Lie algebra factor it conjugates a curve in the
ambient dual group, which the element normalizes, and differentiates. On
the weight condition it uses that $(z,1)$ commutes with `R.group` for
every $z$ in `twistFixed R`. In particular, conjugation by an element $g$ of the dual
group `R.dual` gives a linear equivalence `dualActionOnWeight` of the
weight space, with inverse given by conjugation by $g^{-1}$. If
$y_v=g_v x_v g_v^{-1}$, this equivalence intertwines the two Frobenius
operators at $v$ (`conjugacy_action`). The lemma `euler_equiv` applies
`Langlands.LocalFactor.eulerPolynomial_conj` to the restricted operators.
Their Euler polynomials agree, so in `change_rep` the same function
satisfies `HasPartialL` for both families. The element $g_v$ may depend
on $v$.

## Induction

The proof is an induction on the derivation of `QuasiAutomorphic`. The
automorphic case is the assumed continuation for families satisfying
`Occurs`, the occurrence in the discrete spectrum of X.5.1, pp. 1205–1206.
The change of representatives is `change_rep`.

At an elliptic transfer from the model `N` to the model `M`, the lemma
`transfer_step` applies `adjointLFactorization` to the common lifts in the
endoscopic extension given by `SphericalTransfer.Matches`, with $q_v$ the
absolute norm of the prime at $v$. `SphericalSystem.Compatible` supplies
the centralizing condition on the endoscopic cocycle. For each nonzero
summand choose a representative $z$ of the indexing coset. By the first
clause of `adjointWeightDecomposition` the summand is the intersection of
the weight space with the fixed space of
$\operatorname{Ad}(\widetilde s_{M'}z)$. `SphericalSystem.Compatible`
gives a test $B$ for `N` in the family `D` and an equivariant
identification of this intersection with the weight space of $B$. The
induction hypothesis supplies the continuation for $B$ along the source
family.

The lemma `transfer_piece` evaluates equivariance at each common lift, so
`euler_equiv` identifies the Euler polynomial of the intersection with that
of $B$ at every place. The continuation for $B$ therefore works for the
intersection. Choose these functions on the finite support of the
decomposition and apply the product clause of `adjointLFactorization`.
This gives a meromorphic continuation with the required Euler product for
the original family.
