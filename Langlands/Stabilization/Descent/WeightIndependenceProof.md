# Independence of the root functions on stable coefficients

`System.weightIndependence` proves `System.WeightIndependenceStatement`.
For each proper Levi occurrence, both weighted forms on
\(SA^{\tilde M}(V,\mathcal O)\) agree for any two admissible systems of
root functions as in VI.1.10 (pp. 604–605). For the stable form the
coefficient first descends to the stable test quotient. Taking one system
to be `RootStrata.unscaled` gives the stable comparison of the lemma in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.3, pp. 695–696.

The hypotheses specify stable transfer-orbital subspaces `allowed`
containing every \(SA\). Each rational-class coefficient in \(A\) must
belong to the complex span of the supplied rational orbital distributions.
The rational orbital identity, stable subtraction and weighted transfer
comparison are also hypotheses. The proof leaves their geometric
verification separate.

## Induction and the two comparisons

Strong induction proves the invariant and stable comparisons together.
The induction parameter `System.rank` is the Lie dimension of the simply
connected cover of the ambient derived group. This allows the Levi to
stay fixed in the stable subtraction. In `Series.sum_eq`, `Term.smaller`
gives the strict inequality for each new ambient group. The induction
hypothesis compares the stable forms for the two induced systems of
root functions. Applying the same dual transfer and multiplying by the
same endoscopic factor preserves each equality.

`System.stableWith_satisfies` writes \(SA\) as the invariant coefficient
\(A\) minus a sum of transfers. Linearity reduces the invariant comparison
to the two equalities in the proof of VI.5.3.

* For (2), `invariant_eq` extends the assumed VI.1.14 identity (p. 607)
  from rational orbital distributions to their span by `LinearMap.eqOn_span`,
  then sums over rational classes.
* For (3), `transferred_eq` distributes both weighted maps over the
  endoscopic sum and the finite sum over corresponding classes. Each
  lower \(SA\) belongs to `allowed`, so `TransferIdentity` replaces the
  two weighted transfers by the same parameter series evaluated at the
  two systems (VI.4.8, p. 692 and VI.4.5, p. 686). `Series.sum_eq` applies
  with the centre index of the Levi datum as numerator.

Subtracting gives equality of the invariant forms on \(SA\).
`StableRecursion` now subtracts a further series with the original Levi.
In VI.4.1 (p. 678) this series omits the identity parameter. The `1` in
`Y.sum 1` is the numerator of the endoscopic factor. Applying `Series.sum_eq`
again gives equality after pullback along the ambient stable quotient map,
whose surjectivity gives equality on the quotient itself. Finally,
membership in `allowed` supplies stability of \(SA\), and
`Input.lift_eq_descend` identifies evaluation on the chosen section
with the descended distribution.
