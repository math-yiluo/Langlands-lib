# Why full coverage forces the dual norms

`descentDualNorms` proves [DescentDualNormsStatement](DescentDualNorms.md).
In the equality case of Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 1, III.6.2, p. 382, the ambient roots have type 1
and the identification of the first system gives \(N\widehat\alpha(s)=1\)
for each dual root. Here the hypothesis is full coverage by the first
lifts. The proof deduces the type as well as the dual equation from that
hypothesis on a realized [row](DescentGeometry.md).

## The two tests on a lift

For each absolute root `a`, coverage gives `j` and an integer `n` with
\((W.\mathrm{twist})^n(W.\mathrm{ambient}(j))=a\). The reverse implication
of `Row.Realized.left_iff` puts `a` in `W.left`. Unfolding `Row.left` and
`Row.first` gives two tests on this same lift.

* `OrbitRoot.active` requires the descended **root** character `a.normRoot`
  to take the value \(-1\) at `W.pair.mu` if `a.toRoot.Long`, and \(1\)
  otherwise. This is the sign convention of vol. 2, VII.1.1, p. 749.
* The **coroot** orbit sum gives a dual value \(v_a\), defined by
  `W.dualValue a = W.s (ofAdd a.toRoot.corootSum)`. The second test is
  \(v_a^{d_a}=1\), with `Root.scale` giving \(d_a=2\) for a short
  restriction and \(d_a=1\) otherwise.

## Why every restriction has type 1

The lemma `only_type_one` uses just the first test at a common point.
In the conventions of vol. 1, I.1.6, p. 10, a restriction is short
(type 2) if its double is a root and long (type 3) if its half is a root.
By `Geom.short_iff` a short restriction would give an absolute index
`i` with `S i = 1`, where \(S(i)\) pairs the root with its coroot orbit sum.

Suppose such an `i` exists. In the [orbit calculation](../TwistedElliptic/RootOrbit.md),
`c i` indexes the sum of the root at `i` and its translate halfway around
its orbit. By `Geom.long_iff` the restriction at `c i` is long, taking the
zeroth translate as witness. The restriction at `i` cannot be long by
`not_long_of_S`. Yet `RootOrbit.Twist.N_c` gives
\[
  N(c(i))=N(i).
\]
By `Geom.norm_normsOf` these sums are the pullbacks of the respective
`normRoot` characters along the torus norm. Injectivity of pullback
(`norm_comp_injective`) therefore identifies the characters themselves.
Activity at `W.pair.mu` would give this one character both values \(1\)
and \(-1\). Passing from units to the algebraic closure of the number
field contradicts characteristic zero.

Thus no index has \(S(i)=1\). This excludes short restrictions, and
`Geom.long_iff` excludes long restrictions too, since each would require
an index of this kind. This proves the first conclusion.

## The dual equation

Now \(d_a=1\) for every `a`, so the second test reduces to \(v_a=1\).
This is exactly [DescentDualDatum.Norms](DescentDualDatum.md) for `W.s`.
The sum in `Root.corootSum` runs over one period of the individual root,
so a fixed root contributes its coroot once. The proof ends with these
orbit equations. The passage from dimension equality to coverage and
the subsequent comparison of endoscopic data are separate steps.
