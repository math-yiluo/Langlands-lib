# Decay of quadratic integrals from overlap estimates

For a test on $E×Y$, `HasOverlapBound` requires that the displacement envelope `phaseOverlap` vanish outside a specified additive subgroup in the second coordinate and decay with a specified power of $\max(1,\|z_E\|)$ in the first.

Suppose $f$ is integrable, is supported in the given subgroup in the second coordinate, and satisfies

$$ |f(x)|\max(1,\|x_E-a\|)^m ≤ M. $$

Then `hasOverlapBound_of_decay` gives the overlap bound with constant $2\|f\|_1 2^m M$, independent of the center $a$. Indeed, at least one of the distances from $x_E$ and $x_E+z_E$ to $a$ is at least half the displacement. Apply decay to that factor and majorize the other by the sum of the two absolute values. Translation invariance gives the integral estimate, and the subgroup condition is preserved by differences.

For a quadratic phase with polarization through $(T,V)$, assume the test and its positive Fourier transform have overlap bounds with exponent $d+1$ and constant $C$, where $d=\dim E$. Assume the Fourier inversion, measurability and integrability hypotheses of `PhaseAmbiguity`. The graph displacements must belong to both finite constraints, and the stronger of the two overlap bounds gives decay with the maximum of the two real norms. Thus if these finite constraints and real radius $H>0$ exclude nonzero lattice points for a lattice of covolume one, `norm_quadratic_integral_sq_le_of_overlap` bounds the squared absolute value of the inverse phase integral by $2C(4/H)^d$. This follows by applying `integral_le_of_polarGraphBox` to the ambiguity function on the polar graph.
