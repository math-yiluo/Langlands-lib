# Twisted stabilization on the global Hecke space

`HeckeTwistedStatement` gives a reduction of Arthur, *The endoscopic
classification of representations*, (3.2.3) and Hypothesis 3.2.1,
pp. 134–137, and Mok, arXiv:1206.0882v5, (4.2.1) and Hypothesis 4.2.1,
pp. 88–90, to the spectral comparison at pairs and the identifications
below. The spectral comparison is Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, X.8.1 (2), p. 1241.

## The two sides

Fix a normalized [Levi family](HeckeSplit.md) \(H\) on the ambient
Hecke space. At each nonnegative radius \(t\), \(I_t\) is required on
the covering levels to evaluate by the selected terms at height zero.
`HeckeLevi.AtTest` uses the same adelic twist, semi-finite coefficients
\(d\), spectrum and norms for the joint labels and the endoscopic
comparison. The central subgroup is trivial by `H.central`, so the
character on that subgroup is trivial as well.

For a full `AdelicEndoscopicFamily` \(B\), `HeckeDiagram.Twisted`
indexes the Hecke system by the representatives \(j\) of \(B\) itself.
Its finite sets are \(B.E(V)\). Each representative has a quasisplit
site of the [ordinary recursion](HeckeProper.md), with stable form
\(L_{j,t}\) the pullback of the residual there. Its weight is the
[reduced weight](HeckeWeight.md) of the actual datum, with component
order \(2,2,1\) in the split general linear, quadratic general linear
and even orthogonal models respectively. The model, reductivity,
Cartan and character module hypotheses of the weight comparison are
explicit.

## Inputs

* From the twisted trace formula one needs `ExpandsAt` and the fixed
  radius trace formulas with the [pair identifications](HeckePairSum.md).
  From spectral stabilization one needs semi-finiteness, `B.Inputs`,
  `PreservesSize` and `AtPairs B d V` for each sufficiently large level
  containing the prescribed bad and ramified places. The last is the
  identity of normalized coefficients at each pair in X.8.1 (2),
  including the support convention of [HeckeSize](HeckeSize.md).
* `Covers` asks that every global test admit one such joint realization,
  with the unit outside the chosen level. This permits enlargement even
  when the test already belongs to a smaller spherical level. There
  must be matching tests in the spectral and Hecke presentations and
  [ordinary alignment](HeckeOrdinarySum.md) of these tests at every
  active source, including the recursive subtractions of X.5.8.
  These are compatibility hypotheses on transfer and on the two
  trace formulas. The ordinary diagram must satisfy `Inputs`, and the
  Hecke transfer system must be admissible.
* `HeckeCentre.Laws` collects the weight comparisons. `HeckeRegroup.Laws`
  collects the spectral summation and transfer results. The other
  premises are the fixed radius, pair sum, component, proper induction,
  ordinary dictionary and ordinary sum statements.

## Conclusion

The weights coincide with `B.weight`. At every \(t\geq0\), simultaneous
matches exist and every family of matching representatives satisfies
\[
 I_t(f)=\sum_j \iota(G,G'_j)L_{j,t}(h_j)
\]
with `HasSum` convergence. For a test of level \(V\supseteq X.V\)
all matching values outside \(B.E(V)\) vanish. The finite identity at
that level requires matches only on \(B.E(V)\). The conclusion also
gives [`Stabilizes`](HeckeCorollary.md) with these same stable forms
and the input level expansions.

The passage between levels uses stability of the ordinary residuals.
Two matches of the same test have the same stable orbital integrals,
and an inactive datum admits the zero match. Thus the single enlarged
level used to sum the pair identities suffices for the assertion at
every admissible level.
