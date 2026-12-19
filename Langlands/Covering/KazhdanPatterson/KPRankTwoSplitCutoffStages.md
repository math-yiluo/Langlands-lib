# Integration of a truncated orbital function in stages

Let $G$ be a second countable locally compact Hausdorff group, $\Gamma$ a discrete subgroup, $Z$ a closed subgroup, and $L=\Gamma\cap Z$. A cutoff $C$ lives on $\Gamma\backslash G$ and an orbital function $f$ on $Z\backslash G$. Their product

$$
 F(Lg)=\mathbf 1_C(\Gamma g) f(Zg)
$$

is `cutoffOrbit`. It is measurable for measurable data. This construction applies to a rational group and a split centralizer.

Use compatible measures on $L\backslash G$, $Z\backslash G$ and $L\backslash Z$, with counting measure on $L$ and the same right invariant measure on $Z$ in the two relevant formulas. Assume $F$ is integrable. Let $S\subset G$ project onto a set containing the nonzero locus of $f$. Suppose that for $g\in S$ and every complex $c$,

$$
 \int_{L\backslash Z}\mathbf 1_C(\Gamma xg)c\,d\nu_Q(Lx)=w(Zg)c.
$$

Then `integral_cutoffOrbit` gives

$$
 \int_{L\backslash G} F\,d\nu_L=\int_{Z\backslash G} w f\,d\nu_Z.
$$

The proof specializes `IsCompatible.integral_in_stages` to counting measure, identifying $L$ with its copy in $Z$ and checking that the identification preserves counting measure. At points with nonzero orbital value, a change of representative from $g$ to a point of $S$ is absorbed by right translation on $L\backslash Z$. At all other points the fibre integrand is zero. No bound on the total mass of this intermediate quotient is required.
