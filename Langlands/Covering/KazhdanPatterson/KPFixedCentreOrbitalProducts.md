# Trace products away from a fixed supercuspidal place

`KPTraceCoverData.HasOrbitalProducts` is a form of the weighted trace identity
`HasKPWeightedTraceProduct`. Fix a finite set $Y$, twisted local groups with
splittings, Haar measures, target representations $\rho_v$, a family of
representations $\pi_{j,v}$ and a predicate $A$ on the index set. There are
complex coefficients $d_j$ such that

$$
 \sum_{j:A(j)} d_j\prod_{v\in Y}\operatorname{tr}\pi_{j,v}(f_v)
    =\prod_{v\in Y}\operatorname{tr}\rho_v(f_v)
$$

in the sense of `HasSum`, with zero terms off $A$. The same coefficients
work for every tuple of Schwartz–Bruhat functions on the twisted groups
supported on regular powers with at least one factor supported on elliptic
powers. The definition makes no assertion that individual coefficients are
nonzero or positive.

`exists_orbitalProducts` proves this for the models of a discrete sector
expansion with fixed central character. The predicate says the summand lifts
the given ordinary cuspidal representation at every finite place outside $Y$.
The theorem assumes fixed-centre local targets, a selecting pair at a place
$i\notin Y$, spherical orbital transfer in rank at least two, tame targets
and averaged units off $Y\cup\{i\}$, and detection of the ordinary source for
$Y\cup\{i\}$. It uses compatible central characters with the split-centre
conditions, the measure and restricted tensor realization hypotheses, and a
matching pair at infinity with ordinary smoothness and covered convolution.

## Proof

Choose the local pair at $i$ for the ordinary component model and use its
Haar measure there. `HasOutsideUnits.exists_orbitalPowerTensor` gives two
families of nonzero local multipliers $a_v,b_v$. Fix the covered complement
using the chosen test at $i$, the tame tail and the prescribed infinite
factors. `exists_powerSum` supplies common coefficients for this complement.
For any allowed tuple the fixed pair gives both supercuspidal witnesses for
`RealizesRestrictedTensor.exists_productCuts`. The elliptic witness lies in
$Y$. Thus `HasEllipticMatchingFactors.isolatedTrace` isolates the trace with
lifting imposed outside $Y\cup\{i\}$. For every nonzero summand weight,
`IsLiftCoefficient.lift` imposes lifting at $i$ as well. This gives equality
of the two sums term by term, including at zero weights.

On the ordinary side, `HasKPSourceDetection.exists_factor` gives a nonzero
constant $z$ independent of the tests. `kpInsertTest.prod` splits off the
nonzero ordinary trace $t_i$ at $i$. The local character lifts turn the other
factors into target traces times $a_v$. After removing the covered multipliers,
the extra factor on the target side is
$k=(\prod_{v\in Y}a_v)t_i z/(\prod_{v\in Y} b_v)$. The final coefficients
are those of `exists_powerSum` divided by $k$. This derivation uses the
selector at the fixed place only and allows the elliptic witness to vary.
