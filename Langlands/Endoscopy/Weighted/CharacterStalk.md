# Arithmetic stalks and the component projector

Let $X$ and $Y$ be separated schemes of finite type over a finite field $k$,
and let a commutative group scheme $G$ over $k$ act on $Y$. Fix a prime
$\ell\ne\operatorname{char} k$, a bounded constructible complex $K$ on $X$
with coefficients in $E=\overline{\mathbb Q}_\ell$, and a character
$\chi:G(\bar k)\to E^\times$. For a finite point $x$ of $X$,
`WeilTrace.CharacterStalk` identifies each ordinary arithmetic
cohomology stalk of $K$ at $x$ with the simultaneous $\chi$-space in
$H_c^i(Y_{\bar k},\overline{\mathbb Q}_\ell)$. The identification must
intertwine the Frobenius on the stalk with geometric Frobenius on the
ambient compact cohomology. This is the character version of the
translation-invariant fibre condition in `Ngo.Nonstandard.StableFiber`.

Assume further that $G$ is locally of finite type with finite geometric
component group $B$. Write $c:G(\bar k)\to B$ for the component projection
and choose a section $s$ on points. For translation $t_p$ by $p$,
`compactTranslationAction` gives a representation $\rho$ of $B$ satisfying
$\rho(c(p))=t_p^*$. Commutativity makes these pullbacks multiplicative
despite the reversal of composition. For a character $\kappa:B\to E^\times$,
the endomorphism `componentAverage` in degree $i$ is
$$
 |B|^{-1}\sum_{b\in B}\kappa(b)\,t_{s(b^{-1})}^*
 = |B|^{-1}\sum_{b\in B}\kappa(b)\,\rho(b^{-1}).
$$
Surjectivity of $c$ identifies the $\kappa$-space of $\rho$ with the
simultaneous character space for $\kappa\circ c$. Thus
`FiniteCharacter.projector_isProj` proves `componentAverage_isProj`.

`CharacterStalk.of_average` assumes in each degree a splitting of this
average through the stalk with Frobenius-equivariant inclusion. The
inclusion has a left inverse and takes values in the character space.
Every vector in the space is fixed by the average and so belongs to the
image of the inclusion. This gives the required equivariant linear
equivalence.

At a rational point over $x$, `CharacterStalk.trace` identifies the
arithmetic trace of $K$ with `Ngo.Counting.characterTrace` for any
operators restricting Frobenius to these character spaces. The residue
degree divides one, so the local power trace formula uses the first power.
Conjugacy in each degree gives equality of traces and hence of their
alternating sums.
