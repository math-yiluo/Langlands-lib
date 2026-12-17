# Detecting finite pairs with a separate place of orbital matching

`KPTraceCoverData.HasDetectingLocalPair` is the finite input to a comparison
with a distinguished place $a$ for supercusp forms and a place $b$ for
elliptic support. It combines `LocalTest` with the matching conditions from
`HasFiniteMatching` and a nonzero distribution trace on the ordinary model.
For every choice of Borel Haar measures on the two centres, one may choose
an ordinary Haar measure, a Schwartz–Bruhat function on the linear group and
a locally constant covered test. Matching concerns their central averages.

* At $a$ the requirement is `kpTraceFiniteMatch`, the orbital integral identity
  at every regular power. Both unaveraged tests must be supercusp forms, with
  the covered condition transported through the local equivalence.
* Away from $a$ the averages must satisfy `IsKPPowerMatch`.
* At $b$ the averages must also have regular elliptic support.

`detectingLocalPair_of_ne` establishes this condition at every $v\ne a$
given fixed-centre local targets, compatible characters, triviality on the
positive split centre and an ordinary discrete series witness at $b$.
It makes no assertion of existence at $a$.

The argument at $b$ specializes `exists_kpEllipticIndicatorPair` to the
singleton target family, as in `near_auxiliary_prescription`. The ordinary
component is essentially square integrable by equivalence to the given
witness. The indicator identity gives ordinary trace one and the transfer
factor is nonzero. This proves `exists_detectingEllipticPower`. At the other
places `exists_detectingRegularPower` suffices. In both cases
`exists_cuspPowerFactors` supplies the matching tests, including elliptic
support when required. Its trace identity expresses the ordinary trace as a
nonzero scalar times the nonzero target trace.
