# The hyperspecial lattice test through the covering map

`CoverDifferential.lattice_iff` compares a topologically nilpotent $X$ on
$G$ with $Y$ on a simply connected $H$ when $X-fY$ is central, where
$f$ is the injective differential of $i:H\to G$. The bound is imposed on
$G$. The map extends between the reductive models $N\to M$, and the
integral points upstairs are the inverse image of the integral points
downstairs.

By `exists_exponential`, $Y$ is topologically nilpotent with exponential
$h$ in $H(F)$. These properties pass to $fY$ and $i(h)$. Since $X$ and
$fY$ have identical brackets, `IntegralExponential.mem_hyperspecialLattice_iff`
on $G$ puts either both or neither in the lattice of $M$. If $Y$ is
integral the model map gives integrality of $fY$. In the other direction
`hyperspecialExponential` on $G$ gives integrality of $i(h)$, hence of $h$.

To finish, `mem_of_exp` uses the argument of `HyperspecialExponential.Adjoint`
in the direction from the group to the Lie algebra. Since $f$ is injective,
$e\dim H+1<p$ follows from the corresponding inequality on $G$ for the
absolute ramification index $e$ and residue characteristic $p$. In a basis
adapted to the lattice of $N$, both $\operatorname{Ad}(h)$ and its inverse
are integral. The matrix exponential criterion gives integrality of
$\operatorname{ad}(Y)$, so bracketing by $Y$ preserves the lattice of $N$.

If $Y\ne0$ then $fY\ne0$, and the ambient bound implies $p\ne2$. The
auxiliary lemma `mem_of_bracket` isolates the denominator argument of
`HyperspecialExponential.Lie` under just this residue characteristic
condition. Clear denominators by a power of a uniformizer. For a positive
power the scaled vector has central reduction by bracket preservation,
and nilpotent reduction in a faithful integral representation by the power
limit. `IntegralExponential.fibre_zero` forces the reduced matrix to vanish.
Dividing the integral vector by the uniformizer decreases the exponent by
one. Induction yields integrality of $Y$ itself, and the zero vector is
integral without any residue characteristic restriction.
