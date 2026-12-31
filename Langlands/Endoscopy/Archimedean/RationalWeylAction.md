# The rational Weyl action on the Levi sum

MW IV.1.4, p. 433 uses the natural action of $W(\widetilde M_0)$ on the direct sum of elliptic Paley–Wiener spaces. `RationalWeylActionStatement` constructs this action in coordinates under explicit hypotheses on the inducing data. The base $A$ can be any twisted Levi, with the minimal one giving the indexing convention in MW. `LeviEnumeration` includes every embedded twisted Levi above $A$ once. By `LeviEnumerationStatement` the index is finite, so `PW.Levi.Families` models the sum by a product.

The group scheme and rational twist are given in a rational chart. The group of rational points carries a real reductive group structure. For each index $a$ there are inducing data $C_a$ with elliptic representatives indexed by $i$. `LeviEnumeration.WeylCharts` requires the following comparisons.

* The ordinary Levi subgroups of the inducing data and of the algebraic presentations agree on rational points.
* There are real coordinates for the twisted split centers in the specified dimensions. Conjugation by each rational normalizer of $A$ acts isometrically between the corresponding real spaces.
* For each transported Levi and each elliptic representative there is a target representative up to conjugation in the target Levi and a phase, in the sense of `LeviTraceData.Takes`. Such comparisons preserve the chosen size function.

No action on functions is assumed. These hypotheses do not by themselves identify the height functions or sizes with canonical geometric or infinitesimal data.

For $s\in W(A)$ take **any** representative $g$ of $s^{-1}$. If it takes Levi $a$ to $b$, carries $i$ to $j$ with phase $c$, and induces the unitary parameter map $u$ in the sense of `SplitChart.Induces`, the formula is
$$
(\rho(s)f)_{a,i}(z)=c\, f_{b,j}(u z).
$$
There is exactly one action by continuous complex linear equivalences satisfying all these equations. A family is fixed precisely when $f_{a,i}(z)=c f_{b,j}(u z)$ for all rational normalizers, all the indicated comparisons and all purely imaginary $z$.

The construction combines inverse coset representatives and their product law with uniqueness of the transported Levi, functoriality of the maps on the split duals and the phase law. `LeviWeylActionStatement` then applies. Changing the representative leaves the source Levi coset unchanged and multiplies the transporter on the left by an element of the target Levi, preserving the formula.
