# Continuing the Whittaker normalization

AGIKMS, pp. 70–71, uses the tempered case and analytic continuation to
identify the upper operator of Theorem 3.4.2 with the Whittaker-normalized
twist of the standard module. `FlatWhittakerStatement` gives a derived
criterion for this continuation over a nonarchimedean field.

For fixed smooth blocks and a complex parameter vector $s$, write $I_t$ for
the normalized induction at $t$. The map $E_t:I_0\to I_t$ keeps the section
on the maximal compact subgroup fixed. For a linear equivalence $W$ on
$I_0$, `flatOperator W t` means $E_t W E_t^{-1}$.

Suppose that the additive character is invariant under the field
involution, $W$ is involutive, and the transported operator intertwines
the pinned twist on $I_{zs}$ for every complex $z$. Suppose also that the
space of Whittaker functionals for the entrywise character on each
$I_{zs}$ has a nonzero generator. If $W$ fixes a nonzero Whittaker
functional at zero by precomposition, the transported operator fixes
every Whittaker functional along the line.

The reason to expect this criterion is that precomposition acts on the
Whittaker line by a sign. If both signs occurred, one could take a vector
in each eigenspace of $W$ detected by some Whittaker functional at a point
of the corresponding sign. At every parameter at least one of these two
vectors would then be killed by the Whittaker line. In dimension one this
means membership in the character relations, hence vanishing under some
compact character average along a countable exhaustion. In the fixed
compact model the averages of each vector depend weakly analytically on
$z$, as in `CocycleCompactWhittaker`. Each average is nonzero where the
vector is detected. Its zero set is therefore at most countable. A
countable union of these sets cannot cover the complex plane. This
argument explains why the criterion asks for no analytic choice of
Whittaker generators. This module states the criterion.
