# The global defect on pointed normalization strata

`pointedStratumDefect` proves `PointedStratumDefectStatement`. It combines
constancy on strata in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
Lemma 5.6.1 (p. 100), with the kernel description and dimension formulas of
Proposition 4.8.2(3) and §§4.9.1–4.9.5 (pp. 68–70).

## A stratum value independent of the splitting lift

The twisted Weyl torsor and `torusChartBaseChange` give the invariant action
on the pulled-back cover. The helper `chartComparison` rewrites the changed
evaluation and uses `parameterBaseChange` to construct the cartesian square
of regular bases. Along its map $l$, `cameralDeltaBaseChange` compares both
the geometric values of `cameralDelta` and the values of `deltaAtPoint` at
arbitrary scheme points.

`cameralNormalizationRepresentability` gives a universal normalization.
After fixing a mark, `pointedStratification` gives normalization strata.
Surjectivity of the splitting cover gives a lift of the mark over the
algebraically closed field. The Weyl group order remains a unit and the
pulled-back splitting gives a free outer deck action. For any radicial
stratification, `deltaConstantOnStrataFreeDeck` now allows a simultaneous
choice of numbers $\delta(i)$ indexed by the strata. If $f$ forgets the
pointing and $\Delta_0$ denotes the original cameral defect, the scheme
point comparison gives

$$
\delta(\operatorname{label}(z))=
\mathtt{deltaAtPoint}(\Delta_0,l(f(z))).
$$

This choice precedes the choice of a particular splitting lift. For each
lift, `pointedMonodromy` gives the unique monodromy labelling.

## From a geometric point to a stack kernel

At an $\Omega$-valued point $z$, apply the constancy formula to the image
of the closed point of $\operatorname{Spec}\Omega$. Extension invariance
and `deltaAtPoint_closedPoint` identify its value with the geometric defect
at $f\circ z$. The geometric comparison then gives
$n=\Delta_0(\Omega,l\circ f\circ z)$ for the stratum value $n$.

`pointedComponentBaseChange` verifies regularity of the projected toral
coordinate. `pointedCameralFactors` supplies the marked component, adapted
frames, restriction of units and the local factors of the resulting fixed
map $j$. Applying `picardDiscProduct` to $j$ discharges the product
hypothesis for those factors. Thus the stack kernel, which remembers a
trivialization of the extended torsor, has a smooth representative
isomorphic to the product of the local kernels. Its dimension witnesses
`HasGlobalDefect`. By `globalDefect_eq_iff` the numerical `globalDefect`
equals $n$. Rewriting with the same geometric comparison gives the two
conductor formulas for $n$ on the same discriminant support. This argument
makes no claim about the affine rank of the group of isomorphism classes.
