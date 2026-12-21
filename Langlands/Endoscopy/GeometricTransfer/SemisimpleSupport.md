# Support over a semisimple set

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
I.5.1 (p. 119), I.5.4 (pp. 129–130) and I.5.6–7 (pp. 131–135) impose
support by prescribing the semisimple part. Here the support set is written
using commuting rational decompositions in a twisted group.

`unipotentPoint` tests a rational point $v$ in every finite-dimensional
algebraic matrix representation $\rho$ by nilpotence of $\rho(v)-1$.
Conjugation preserves this condition, since powers of the deviation from
the identity transform by conjugation. `overSemisimple` consists of the
points $v s$ with $s$ in the given set $\mathcal O$, $s$ twisted semisimple
in the sense of [Source](../SimultaneousTransfer/Source.md), and $v$
unipotent in the rational centralizer of $s$. This describes the support
set using the Jordan decomposition without choosing a function taking a
point to a semisimple part.

`sourceOver` and `stableOver` intersect the [geometric
subspace](FiniteOrbits.md) with the forms supported over $\mathcal O$.
For stable auxiliary tests the constraint is on the projection of the
argument. In particular `stableOver_empty` proves that an empty set of
corresponding classes contributes zero.

## Comparison with parameter fibers

`OrbitRepresentatives` takes finite rational representatives for
$\mathcal O$ and a finite list covering the unipotent classes in each
representative's centralizer. `finiteOrbits` proves that the products of
these representatives cover `overSemisimple` up to rational conjugacy.
Indeed, write $s=x^{-1}rx$. Then $xvx^{-1}$ belongs to the centralizer of
$r$, where it is conjugate to a member of the finite list. Composing the
two conjugations gives the required product representative.

`JordanParameter` assumes existence of the rational decompositions and
the identity $p(vs)=p(s)$ for each such decomposition. Thus agreement of
$\mathcal O$ with $p^{-1}(S)$ on semisimple points alone implies

$$
p^{-1}(S)=\mathrm{overSemisimple}(\mathcal O).
$$

Combining the two results gives `sourceOver_eq` and `stableOver_eq` for
the local orbital quotients. The rational decompositions, parameter
compatibility and representative data are hypotheses. For I.5.7 the sets
to use are a stable semisimple class and its corresponding unions on the
endoscopic and Levi spaces.
