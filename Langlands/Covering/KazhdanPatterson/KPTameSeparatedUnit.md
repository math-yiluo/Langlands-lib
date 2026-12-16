# Tame unit comparison with a variable normalization

Work over a characteristic zero nonarchimedean local field containing a primitive
$n$th root of unity. Assume $n$ is odd and prime to the residue characteristic,
Mezo's Assumption 1 holds and the splitting is over the integral subgroup.
Fix a Levi and a distinguished block. A relative translation multiplies each
block by an $n$th root of unity, with multiplier one on the distinguished block.

`IsTameNormalization n W` means that $W$ is a complex class function satisfying
$W(g^n)=W(g)$ whenever the torsion part of a topological Jordan decomposition
of $g$ is a polynomial in its own $n$th power. The constant function one gives
the unnormalized comparison.

For $x$ primary in every block, `exists_tame_translate` picks a single relative
translation $a$ independent of $W$, of the Levi weight and of the conjugator.
For every such normalization and weight, the weighted integral unit function on
the conjugates of $ax$, normalized by $W(ax)$, agrees with the weighted covering
unit function on the stars of the conjugates of $x$, normalized by $W(x^n)$.
All other relative translations give zero on the linear side. No regularity
condition is imposed on $x^n$.

The proof extends the integral representative argument in `KPTameWeightedUnit`.
If some conjugate of the power is integral, pass to an integral Levi conjugate
of $x$. Use `exists_tame_aligned` to align its torsion part by a translation.
The defining identity for $W$ now applies, the odd splitting gives the unit
identity, and the weight vanishes on the remaining translates by the two-part
Levi argument of `KPTameWeightedDescent`. Return to the original representative
by left Levi invariance of the weight and conjugation invariance of $W$. If no
conjugate of the power is integral, both unit tests vanish everywhere.

`tame_integral_transfer` pulls this identity back to any measured space of
parameters for conjugators. The family of linear integrals has sum equal to the
covering integral, and integrability of all linear terms is equivalent to
integrability of the covering term. Both claims follow from the single possibly
nonzero term. The integral identity uses the total Bochner integral convention
and supplies no independent convergence assertion.
