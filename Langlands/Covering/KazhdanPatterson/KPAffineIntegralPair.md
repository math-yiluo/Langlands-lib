# Integral trace ratios for the tame affine pair

For a local comparison datum $p$ of rank $m+1$ and degree $n$ in
`KPTracePlace`, `IntegralPair` requires a pair of Schwartz–Bruhat tests
with the following properties.

* Both tests are supercusp forms and have vanishing nonelliptic orbital
  integrals. The linear test matches the unnormalized coefficient sum of
  the covering test at every regular power.
* For every linear central Haar measure there is a covering central Haar
  measure giving central matching simultaneously for all smooth linear
  scalar characters and compatible genuine covering characters.
* The normalized linear trace `p.linear` is nonzero. For every covering
  constituent `a` of type `p.Term`, its trace `p.cover a` is a nonnegative
  integer multiple of this number.

`kpAffineIntegralPair` proves `KPAffineIntegralPairStatement`. Suppose
$|n|_F=1$, the linear scalar character is trivial, and for a uniformizer
and a nontrivial residue additive character the test with all affine
weights one has trace $\mu(I^+)$ for the linear measure of $p$. Then such
a pair exists.

## Proof

Take the splitting subgroup $S$ of `kpAffineSplitting`. Its volume for
the covering measure $\nu$ satisfies $\nu(S)=\mu(I^+)$. Indeed,
`kpSheetVolume` extends local volume equality to any compact open set
where the projection is injective. Compact induction gives the result for
all subsets of that set, using the partition of a subset of a union into
its intersection with the first open set and its complement there. Openness
of the projection makes the corresponding cut downstairs measurable.

Choose all covering affine weights equal to $1/n$ in the residue field.
`KPAffineCoverOrbit`, `KPAffineGenericMatch` and `KPAffineGenericCentral`
supply the supercusp, vanishing and matching properties together with the
constant term calculation for `kpAffineRootSum`. The linear weights are
one, and each of the $n$ scalar root translates has the same trace by
trivial scalar action. At a tame place `kpCharacterLiftConstant_of_tame`
gives the centre degree $d=\gcd(n,m+2(m+1)c)$ as lift constant. Thus the
normalized linear trace is
$$
 d^{-1}n\mu(I^+)=(n/d)\nu(S)\ne0.
$$
The divisibility theorem `kpAffineCoverTrace` gives precisely the required
integer multiple for every covering constituent.
