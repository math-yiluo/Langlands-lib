# Auxiliary selection by matching supercusp forms

`kpAffineComparisonPair` proves `KPAffineComparisonPairStatement`. Take
positive rank and degree $n>1$ over a characteristic zero nonarchimedean
local field containing a primitive $n$-th root of unity, with $|n|_F=1$.
Use either specified orientation of the Hilbert pairing, the corresponding
diagonal cocycle law and any local splitting data for the twisted cover.
Given a Haar measure on $F^\times$, there exist a covering centre Haar
measure and two Schwartz–Bruhat functions $f,\tilde f$ with the following
properties.

* The functions give a `KPComparisonPair` for every faithful coefficient
  character and every linear central character with open kernel. They work
  for either or both auxiliary roles. In particular they match after
  central averaging, are supercusp forms, have vanishing nonelliptic
  orbital integrals and vanish on the singular set.
* Both functions take the value $1$. Where $\tilde f$ is nonzero its
  projection is regular elliptic. Where $f$ is nonzero, the argument and
  its $n$-th power are regular elliptic and the orbital integral of $f$ is
  nonzero for all the indicated compatible measures.
* For an irreducible admissible linear representation with scalar
  character $\omega$, nonzero trace on $f$ implies supercuspidality and
  $\omega|_{\mu_n}=1$.

`IsKPAuxiliarySelector` collects the value, support, orbital and trace
properties on the linear side. The trace implication is conditional on
nonvanishing.

## Construction and selection

The tame reduction of a primitive root is primitive. It gives a nonidentity
residue unit, so duality supplies a nontrivial multiplicative character.
Choose also a nontrivial additive character and a uniformizer. Apply
`kpAffineSplitting` to obtain the compact open lift of the Iwahori radical.
The tests from `kpAffinePowerTest_properties` and `kpAffineCoverTest` then
satisfy all the geometric conditions. `kpAffineMatching` supplies a single
measure for matching them uniformly in the two character parameters.

For the trace assertion, expand the power test as a sum of scalar
translates of the affine elliptic test. A nonzero trace on a summand gives
a nonzero trace on the untranslated test by the scalar action. Expanding
the latter in affine generic tests yields a nonzero term. Every coordinate
of the corresponding parameter tuple is nonzero since the multiplicative
character vanishes at zero. Now apply
`AffineGeneric.isSupercuspidal_of_distribution_ne_zero`. Finally the power
test is unchanged by translation by a scalar $n$-th root of unity, so the
trace is fixed by the corresponding scalar. Nonvanishing forces that
scalar to be $1$.
