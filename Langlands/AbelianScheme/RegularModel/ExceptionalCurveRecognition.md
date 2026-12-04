# Numerical recognition of a first-kind exceptional curve

Let \(E\) be a proper integral scheme of dimension at most one over \(k\)
and let \(j:E\to X\) have invertible kernel ideal \(I\). The theorem assumes
that \(E\) has arithmetic genus zero and that the degree of \(j^*(I^\vee)\)
is the negative of the constant-field degree. For an effective Cartier
inclusion, \(j^*I\) and \(j^*(I^\vee)\) are the conormal and normal bundles,
and the degree of the normal bundle is the self-intersection.

The constant-field comparison preserves arithmetic genus zero and gives
degree \(-1\) for \(j^*(I^\vee)\) over the constants. The two pullbacks are
inverse line bundles, so degree additivity gives degree one for \(j^*I\).
In the Cartier inclusion case, this is the numerical recognition in the
Stacks Project, version ed88ff78, *Semistable Reduction*, Lemma 11.5
(tag 0CA6, p. 42). [Lemma 11.5](https://stacks.math.columbia.edu/tag/0CA6)

The degree-one characterization identifies \(j^*I\) with the pullback of
\(\mathcal O(1)\) along an isomorphism to \(\mathbf P^1\) over the constants.
The map associated to the degree-one bundle is the one used in the proof
of Stacks Project, version ed88ff78, *Algebraic Curves*, Proposition 10.4,
condition (6) (tag 0C6U, pp. 20–21), via Lemma 10.2. [Proposition 10.4](https://stacks.math.columbia.edu/tag/0C6U)

`ExceptionalCurvePresentation` records this isomorphism and bundle
comparison, the finite extension of the original field, and the genus
and dual degree over the constants. The recognition theorem constructs a
presentation from the numerical hypotheses.
