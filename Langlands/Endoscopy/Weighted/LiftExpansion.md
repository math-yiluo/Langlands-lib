# Factoring the sum over elliptic lifts

Halleck-Dubé, *The weighted fundamental lemma for non-split groups*,
arXiv:2611.26750v1, Lemma 16.14 (p. 154), passes from the stable formula
(16.2.3) to the endoscopic formula (16.2.4). This module derives the
finite summation step for one ordered pair of Levi subgroups after
factoring out the common determinant.

`EndoscopicLifts.expand` sums a function of elliptic lifts with the
rational coefficients of `EndoscopicLifts.coefficient`, viewed in
$\mathbb C$. `Full` identifies the comparison groups with the full fixed
centres and requires the ambient fixed centre to lie in every induced
centre. `SplitPair C A B` records the following hypotheses for three
such rows. The two projections keep the parameter and the two Levi
centres fixed. The original restricted ambient centres have product the
original Levi centre, and their intersection has finite index over the
original ambient centre. Every induced centre lies inside its two
restrictions. For every pair of elliptic restrictions the product of
their induced centres is the induced Levi centre.

For $q$ in the ambient row, `term` vanishes when there is no pair of
elliptic restrictions. Otherwise there is exactly one pair $(a,b)$ and
`term_eq` gives

$$\frac{f(a)g(b)}{[Z_a\cap Z_b:Z_q]},$$

where the $Z$ are the induced fixed centres. `factor` proves

$$\operatorname{expand}_C(\operatorname{term}(f,g)) =
  \operatorname{expand}_A(f)\operatorname{expand}_B(g).$$

The proof interchanges three finite sums. For each pair $(a,b)$,
`LiftCoset.fibre_weight` shows that every lift in its full fibre is
elliptic and gives the product coefficient after multiplying by the
fibre cardinality. Forgetting the proof of ellipticity thus identifies
the summation fibre with the full one. Cancellation of its nonzero
cardinality proves the coefficient formula over $\mathbb Q$, which is
then transported to $\mathbb C$. No identification of distinct parameters
having the same root subsystem occurs in the sum.
