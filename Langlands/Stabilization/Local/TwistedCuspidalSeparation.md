# Cuspidal separation on the compact stable quotient

Mœglin–Waldspurger use separation by stable elliptic characters on a
cuspidal class in VIII.4.2, p. 973. This is the separation hypothesis
in [stable comparison](StableComparison.md) and in
[its measured version](TwistedStableComparison.md). The reference to
XI.4.2(i) in the argument on p. 973 needs care. In the 2016 edition
XI.4.2, p. 1275, treats globalization. The local spectral criterion in
XI.5.2(i), p. 1284, concerns all stable tempered characters for a
quasi-split group with inner twist and trivial character.

`TwistedCuspidalSeparationStatement` gives a linear criterion for this
step and isolates the extra induction input. Let \(Y\) be the auxiliary
stable space. The chart \(O\) and identification \(e\) with the stable
compact quotient are in the coordinates of the bottom central average
of [TwistedStableChart](TwistedStableChart.md). Write \(j\) for
`lowerInclusion`, which transports a compact class back along \(e\) and
includes it among the almost compact classes. For the tests `tr` in
the comparison put \(\chi_\rho(x)=\mathrm{tr}_\rho(jx)(0)\).

* The separation premise is equivalent to the following condition
  on every finite-dimensional subspace \(W\) of the stable compact
  quotient on which all the specified constant terms of \(jW\) vanish.
  The restrictions \(\chi_\rho|_W\) span the entire algebraic dual of
  \(W\). This only asserts spanning after restriction to each such \(W\).
* Suppose a family \(V\) of linear forms on the stable compact quotient
  detects vanishing of all regular orbital values. Suppose also that
  each member of \(V\) is a finite linear combination of the \(\chi_\rho\)
  and functionals factoring through one of the specified constant terms
  after \(j\). Then separation holds.

For the spectral application \(V\) is the family of stable tempered
traces, the \(\chi_\rho\) are the stable elliptic tests and the constant
terms are those of proper Levis. Detection is the input corresponding
to XI.5.2(i) in the chosen coordinates. The spanning hypothesis records
the required reduction by parabolic induction. Both hypotheses are
explicit. The statement supplies the implication and the finite-dimensional
criterion without asserting a classification of stable tempered characters.
