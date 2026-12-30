# Solvability and counting torsion on geometric points

The lemmas in `Langlands.GroupScheme.FrobeniusSplitRank` in this file concern
two features of the kernel hypothesis in `FrobeniusSplitRankStatement`.
An element is called $p$-primary here if some power $p^m$ kills it.

## Solvability of the closure

Let $K$ be algebraically closed of characteristic $p$ and let $G$ be an
affine group scheme of finite type over $K$. If all elements of a subgroup
$N$ of $G(K)$ are $p$-primary, the same holds for the points in its Zariski
closure (`p_primary_closure`). Indeed, choose a faithful matrix representation
$\rho$. If its dimension is zero, injectivity alone gives the result. Otherwise
$$
  (\rho(x)-1)^{p^m}=\rho(x^{p^m})-1
$$
shows that $\rho(x)-1$ is nilpotent for $x\in N$. The lemma
`RadicalFieldExtension.isNilpotent_of_mem_pointClosureSubgroup` extends this
condition to the closure. At each point there, choose a power of $p$ at least
as large as the nilpotence exponent. The same identity and faithfulness give
the claim.

In `solvable_kernel`, apply `rationalPointClosureSubgroup` to the image of a
faithful homomorphism from a group of $p$-primary elements. The resulting
smooth closed group is unipotent by the criterion on its rational points in
`Unipotent.PrimePowerPoints`. Its group of points is solvable, hence so are
the image in $G(K)$ and the original group, which embeds in this image.

Now suppose $H\le G(K)$ maps to an abelian group with $p$-primary kernel.
Apply `solvable_kernel` to the kernel, embedded by the two subgroup
inclusions. The extension criterion for solvability gives solvability of $H$.
Then `isSolvable_pointClosureSubgroup` gives solvability of the points in the
closure (`solvable_closure`).

## Comparing two products of units

A homomorphism into $(K^\times)^J$ kills $p$-primary elements by injectivity
of iterated Frobenius (`kill`). In an algebraically closed field $\Omega$,
every unit has an $n$-th root for every positive $n$. A root of a nonzero
element is nonzero, so the same holds coordinatewise in $(\Omega^\times)^I$
(`exists_root`).

For `card_le`, suppose $\pi:X\to(\Omega^\times)^I$ is surjective and
$f:X\to(K^\times)^J$ has the same kernel. Both fields are algebraically closed
of characteristic $p$. Take $n=p+1$. Lift each tuple in $\mu_n(\Omega)^I$
through $\pi$ and apply $f$. Its $n$-th power is trivial by the kernel
equality. Two tuples with equal images coincide, since the quotient of their
lifts belongs to the common kernel. This gives an injection into
$\mu_n(K)^J$. Both fields have exactly $n$ distinct $n$-th roots of unity,
so $n^{|I|}\le n^{|J|}$ and $|I|\le |J|$. No field map between $K$ and
$\Omega$ enters this argument.
