# Restriction at a fixed standard degree

Fix a local system \(L\) and \(N=\deg H_0\). `CriticalStepStatement` gives the restricted implication of `LocalSystem.ComponentEarly` at **every** \(H\) of degree \(N\), conditional on the specified global sources. The comparison system `CriticalDomain.comparisons` retains arbitrary later and spectral predicates. Only the spectral predicate at strictly smaller degree is passed to the sources.

## Scope of the restriction

`CriticalSite` chooses a parameter, induction datum, Weyl word and residual automorphism in the tables of \(L\). Its `place` uses the very same transfer and intertwining operators. `CriticalRow` includes membership of the representative in the identity component, involutivity of this automorphism, a standard row, its globalization with distinguished places, the determinant presentations and simultaneous family. The plus condition applies in the special orthogonal case and reflection is required for the regular pattern.

The domain \(\mathcal A\) is a predicate on these rows. It allows a construction to specify the additional matching of a simultaneous family to a globalization. An application must exhibit a row in this domain. Neither existence of such a row nor a comparison for arbitrary unrelated families follows here.

## Inputs and conclusion

`CriticalDomain.Sources` asks, on this domain, for the earlier Arthur or Mok pair and product inputs of `CriticalPairsStatement`, conditional on assembly, finite tests, spectral tests, `CriticalDegree` and `CriticalSite.Lower`. The latter gives the relations, unitarity of members and spectral conclusion for strictly smaller groups. It includes the residual group of the proper Levi. For an ordered factor the opposite factor must have positive degree to invoke descent this way. Noncentrality suffices for both factors.

Under these inputs and the component, sign, ellipticity, label, readout, pair-selection and degree results, the lower induction hypothesis `Below H` yields `restricted H`. On each matched row satisfying assembly and the tests, this supplies the degree facts and the agreement of **both** distinguished lifts with the projected local signs. It gives the principal disjunction away from a singleton symplectic double, the companion disjunction on that singleton, and their union without a further assumption. These are the case inputs for the projected weak comparison with companions. The result leaves production of the global pairs and their two products to `Sources`. It does not conclude a local scalar identity.

## Mathematical origin

This is an internal specialization of the critical case distinction to the component version of staged induction. The sources for the relative order of comparisons, the singleton and the restriction to connected representatives are as follows.

* J. Arthur, *The Endoscopic Classification of Representations*, Assumption 5.4.1, p. 285 and §6.4, pp. 330–332, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, Assumption 6.4.1, p. 178 and §7.4, pp. 201–204, Proposition 7.4.1 and Remark 7.4.2, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, v3, Appendix D, pp. 180–182, especially D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
