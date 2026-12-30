# Proof of the local test prescription

`PadicKey.padicTest` proves [`TestStatement`](PadicTest.md) over a
nonarchimedean local field of characteristic zero. In X.7.7,
Mœglin–Waldspurger prescribe the value one for local factors on p. 1238
and restrict supports on p. 1239. Here `prescribe` realizes any complex
value at one auxiliary row, with the normalization of X.3.5 (1),
p. 1164. The global construction also imposes cuspidality and character
conditions that lie outside this assertion.

## Interpolation from one match

`prescribe_near` verifies the hypotheses of
[`auxiliaryInterpolation`](AuxiliaryDetectionProof.md) from one rational
match that is strongly regular both in the Levi and in the ambient space.

Write $i$ for the given match and $R$ for the consistent representatives.
By `normClass` and `NormData.locus_eq_fiber` the matching locus is the
rational fibre of the geometric class of $i$. Thus `corresponds_regular`
places the image of every representative in the ambient strongly regular
fibre. It also reflects rational conjugacy there, so distinct representatives
remain in distinct ambient rational orbits. Choose the representative of
the orbit of $i$. Twisted equivariance of the Levi inclusion gives the same
ambient parameter as for $i$. The transfer factor forces the Levi character
to be trivial on the full centralizer. By `centralizer_map_eq` and the
restriction of the ambient character, the required ambient stabilizer
condition follows. These facts give all inputs of `auxiliaryInterpolation`.

## Support and vanishing

Since $W$ is open and $X$ is closed, $W\setminus X$ is an open
neighborhood of the parameter of $i$. Zero-dimensionality gives a clopen
neighborhood $U$ inside it. Apply interpolation over the open inverse
image $Q^{-1}(U)$. The resulting Schwartz–Bruhat test is zero over $X$,
so `classOf_mem_away` gives vanishing of its orbital values near each
exceptional parameter. This is exactly membership in `tests00`, since
the neighborhood filter of a singleton is the point's neighborhood filter.

The lemma `off_cut` uses the support inclusion a second time. Cutting
the test by the indicator of $Q^{-1}(U)$ fixes it, and `eval_project`
makes each orbital value at a parameter outside $U$ zero. Now consider
any other row whose rational matches are all ambient strongly regular
and project outside $W$. By `SourceLevi.eval`, evaluation of the constant
term at each representative is evaluation at its ambient image. All
these values therefore vanish, so their auxiliary sum is zero.

## Detection

At a row with the specified match, `detection` takes $W$ to be the whole
parameter space and prescribes the value one. Thus `constantRow` is
nonzero on `tests00`. In the other case, every row in a neighborhood
has empty matching locus and hence no representatives. The sum defining
`almostAuxiliaryValue` is empty throughout this neighborhood, so its
composition with the epsilon map is zero there. These are the two
alternatives of [`LocalCondition`](PadicDensity.md).

The references above are to C. Mœglin and J.-L. Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2 (2016),
`moeglin-waldspurger-2016-twisted-stabilization-2`, PDF SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
