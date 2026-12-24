# Comparison for one ordered endoscopic split

`FactorCalibrationStatement` is an intermediate result for AGIKMS,
arXiv:2410.13504v3, Appendix D.3, pp. 183–187. It assembles local
hypotheses for the regular test used in Theorem D.1.2 (p. 180), including
the two independent outer averages on the endoscopic side as in Remark
1.6.2(3). The hypotheses concern three groups over one $p$-adic field,
the source of a split `D` and its positive and negative factors.

Fix a classical packet `X`, its Whittaker datum, and connected
coordinates on the three packets, using the distinguished data on the
two factors for the coordinates. `FactorCalibration` requires the
following data and identities.

* Take three germ models for the packet characters, with the same unitary
  additive character. Assume the nonarchimedean group, right invariance,
  continuous action and scalar commutation hypotheses in the constructor.
  The zero fibers satisfy `OrbitFiber`. Give Whittaker lattices at a
  specified source orbit $a_0$ and at every regular orbit of each factor,
  using the corresponding Whittaker data at those orbits.
* The three forms satisfy `ClassicalTriple` with Cartan lines. The three
  torus actions and the self-dual measure give the stated spectral Tate
  quotient for the epsilon factor $\epsilon$. At a distinguished row,
  the source weights use the Whittaker factors. Replacing these by
  splitting weights gives regular slices with coefficients $\Lambda$
  satisfying $\Lambda(a_0)=1$. Each factor has regular slices with all
  coefficients one. The dimension defects of the factors add to the
  source defect. The square powers of the common scale tend to zero,
  the dilation radius has norm less than one, and the three rays are
  eventually rows at a common index with respective multipliers $zw,z,w$.
* The source volume of each lattice coset can be expressed on any finite
  row set by a linear combination of products of the two factor volumes.
  The finite list of pairs of cosets is fixed before the row set is
  chosen. On finite test sets, the source Gauss integrals scaled by
  $\epsilon^{-1}$ and the products of the two factor Gauss integrals
  use a common expansion in volume rows. Assume `FactorNeighborhoods`
  for the group matching predicate on the lifted tests.
* Give outer lifts on all three models. Require `TripleTransport` for
  the simultaneous action on the source and each factor separately.

`ClassicalPacket.FunctionalBound` says that each individual
representation has Whittaker multiplicity at most one. Assume this for
the specified datum on the source and for all data on each factor.
Then `ClassicalPacket.Comparison` is inhabited, with the product of the
regular index sets on the target. In particular this supplies the
indicator formula for product functionals and the connected realization
of matching tests. Existence of the input orbital data, the transfer
equations and the multiplicity bounds are separate hypotheses.
