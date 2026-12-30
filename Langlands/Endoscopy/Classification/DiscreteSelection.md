# Discrete packet extraction from a comparison on global product tests

This is a conditional specialization of the finite Fourier argument of Arthur, *The Endoscopic Classification of Representations*, §7.4, (7.4.12)–(7.4.16), pp. 421–424. The formulation in terms of full component quotients and GL sums is internal to the construction with `DiscreteSamples`.

Fix `C : D.DiscreteSamples x`. For each local character $\chi$, `C.ProductComparison χ` specifies global blocks over a number field with the indicated automorphism and degree, a matching of their local labels and Arthur dimensions, and pair factors with signs. Write $G$ for the full global component quotient, $z$ for the global Arthur class, $q$ for localization, $d$ for `Late.orbitCount` and $\epsilon$ for the root number character. The supplementary family $S$ must realize $y\mapsto\epsilon(-y)\chi(-q(y))$ on its chosen tuple. The auxiliary family $U$ has pairings on the local quotient. The following identity for all three tests is an input.

$$
 d\sum_{y\in G}\epsilon(z+y)\,g_y(f)\,U_{q(z+y)}(t)\,S_{z+y}(w)
 = |G|\sum_k n_k\,\Theta_{\pi_k}(f)\,\Theta_{u_k}(t)\,\Theta_{a_k}(w).
$$

Here $g_y(f)$ comes from `C.Evaluates` at the **unshifted** class $q(y)$, including the local index in that definition. On the right, the rows carry natural weights and full labels, and the last two traces are products. When the group is even orthogonal and every global block degree is even, one further input is a `Reflected` action on the rows retained by the chosen supplementary tuple, with an index-two subgroup and a two-piece connected restriction.

`DiscreteSamples.select` uses `orbit_admissible` and `PlaceMatch.discreteLocalization`. By `evaluates_iff`, the distinguished GL sum gives the provisional value at $q(y)$ plus the local Arthur class. The hypotheses for this evaluation are `ZeroTraceRows` at zero, the ambient principal kernel condition, and ECR1 in strictly smaller degrees. By `full_arthur` this argument is $q(z+y)$. Thus `AuxiliaryLocalization.select` applies, yielding `AuxiliaryComparison` with the supplementary tests removed.

`fromProducts` isolates the remaining auxiliary labels and returns the data for the occurrence construction in `Provisional.Isolation.packet`. The comparison may vary with $\chi$. `first_fromProducts` applies `DiscreteSamples.first` to this isolation and proves ECR1 for the resulting packet. This conclusion precedes comparison with a preassigned table packet. It requires neither ECR1 in the current degree nor unitarity in that degree.

The arithmetic realization of the matching, pair factors, auxiliary packets, reflection and global identity is outside this implication. In particular a comparison restricted to connected components or a smaller space of tests does not by itself provide the identity above.
