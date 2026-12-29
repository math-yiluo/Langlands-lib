# Character values over the field of definition of a chart

Let $C$ realize $t$. Suppose $j:l\to F^{\rm sep}$ is an embedding over
which $C$ is rational in the sense of `Chart.RationalOver`. Assume
`WaldspurgerGood N (ringChar k)` and $\operatorname{rank}_{\mathbb Z}D.X\le N$.
For an automorphism $\sigma$ of $F^{\rm sep}/F$ fixing $j(l)$ pointwise,
`Chart.RationalOver.weight_eq_one` says that every operator $\tau$ realized
by $\sigma$ acts trivially on $D.X$.

In fact the tangent identities from `Chart.Realizes` and `Chart.RationalOver`
have the same left side. Injectivity of `C.expand` and of $\sigma$ shows that
every $F^{\rm sep}$-valued integral linear form kills
$w^{-1}\chi-\chi$, where $w=t.\mathrm{weight}(\tau)$. Applying the coordinate
forms of an integral basis shows that every coefficient of this difference
is divisible by $\operatorname{char}(F^{\rm sep})$ in $\mathbb Z$. When this
characteristic is zero all coefficients vanish. In both cases
`ringChar_dvd_of_natCast` from `FacetTransportProof` gives divisibility by
$p=\operatorname{char}(k)$. Thus $w$ acts trivially on the $k$-valued forms.

If the lattice has rank zero, its automorphism group is trivial. Otherwise
the prime bound gives $p\ge 3$. The image of the weight transport is a
finite subgroup by `weightImageStatement` in `FacetWeightImageProof`.
Faithfulness on that subgroup by `toralRepresentation_injective` in
`FacetWeightDetection` now gives $w=1$.

`Chart.RationalOver.torus` chooses a realized operator using
`WeightImage.exists_realizedBy` and substitutes the identity weight action
in `Chart.Realizes.torus`. Thus the action on the chart torus applies
$\sigma$ to each character value without changing its label.

This is the character calculation in the explanation of
`FacetTameSplitPointStatement` in `FacetTameSplitPoint`, specialized to the
two tangent identities above. It proves the assertion on character values.
Constructing a split pinning over $l$ requires further descent.
