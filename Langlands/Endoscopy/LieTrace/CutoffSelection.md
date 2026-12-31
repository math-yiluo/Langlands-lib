# Finite combinations of cutoffs for short pairs

`CutoffSelectionStatement` is an internal consequence of the averaged
lattice calculation in `ChamberExtrapolation`. Its purpose in the
constant-term argument of Waldspurger (1995), §V, is to use a single
finite linear combination of cutoffs in all the Cartan terms.

Fix a nonnegative integer \(d\), a measurable abelian group \(T\) with
measurable addition and negation, an s-finite translation-invariant measure
\(\mu\), and a measurable subset \(D\) of finite positive measure. Let
\(W\) be a nonempty finite set, \(I\) a finite index set for the cutoffs,
and \(\kappa(j,w,t)\in I\) a choice with measurable fibres in \(t\in T\),
for \(0\le j\le d\) and \(w\in W\).

There exist complex coefficients \(C_i\) satisfying
\[
\sum_i|C_i|\le \sum_{j=0}^d |\mathrm{cutoffCoeff}(d,j)|.
\]
They work simultaneously for every instance of the following data.

* Take a Euclidean root set and Levi space \(R,a\) with relative space
  \(V\) of dimension at most \(d\) and Euclidean measure \(\nu\). The
  families \(-H,K\) are positive orthogonal sets.
* The countable subgroups \(\Lambda\subset T\), \(\Gamma\subset V\)
  have fundamental domains \(D,F\) with \(0<\nu(F)<\infty\). Each
  \(p_w:T\to V\) is a measurable surjective additive map taking
  \(\Lambda\) into \(\Gamma\). Each chamber \(P\) has a permutation
  \(\sigma_P\) of \(W\).
* For \(b:I\to\mathbb C\), \(c\in\mathbb C\), suppose that at every
  \(j,w,t\) with \(t\in D\), the selected value \(b_{\kappa(j,w,t)}\)
  is \(c\) times the finite number of points of \(\Gamma\) in the
  projected hull of a positive orthogonal set. Its projected point at
  each \(P\) must be the projection of \(-H_P+(j+1)K_P\) minus
  \(p_{\sigma_P(w)}(t)\).

Then
\[
\sum_i C_i b_i=\frac{c}{\nu(F)}\,\mathrm{twistedWeight}(R,a,H).
\]
The coefficients absorb the normalization by \(|W|\mu(D)\). The statement
assumes the finite selection and the geometric description of the selected
values. The hull witnesses need no measurable dependence on the shift.
