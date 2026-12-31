# Recovering a finite-dimensional space from one level

Let $X$ be a complex vector space, $P_n$ linear forms on $X$ and $B$ a linear
endomorphism with $P_n(Bx)=P_{n+1}(x)$. The subspace `tailKernel` is

$$
E=\{x\in X\mid P_n(x)=0\text{ for all sufficiently large }n\}.
$$

The index may depend on $x$. This is the eventual kernel construction of
`Tempered.HoweGermProof` applied to general linear forms. The shift relation
gives $Bx\in E$ if and only if $x\in E$, so $B$ induces an injective
endomorphism $T$ on $X/E$.

## Matching and finite dimension

Suppose the forms $P_n J$ for a linear map $J\colon U\to X$ eventually lie
in a fixed finite-dimensional subspace $W$ of $U^*$. Write $q\colon X\to X/E$
for the quotient and $L=qJ$. Every vector of $\ker L$ is eventually killed
by $P_n J$. Apply `Tempered.HoweGerm.simultaneous` to the tail in $W$ to
get one index $n$ that works for the whole kernel. By
`LinearMap.range_dualMap_eq_dualAnnihilator_ker` there is a functional $d$
on $X/E$ with $dL=P_n J$. Thus `match_tail` gives a member $dq$ of the
annihilator $E^\perp$ agreeing with $P_n$ on the image of $J$.

The evaluation map $M\colon U\to W^*$ has kernel contained in $\ker L$.
Composing a linear section of $U\to\operatorname{im}L$ with $M$ embeds
$\operatorname{im}L$ in $W^*$. In particular this image is finite-dimensional.

Now assume that every forward $B$-orbit eventually stays in the image of $J$.
Every forward $T$-orbit then eventually stays in $\operatorname{im}L$.
The proof of `finite_of_orbits` considers

$$
Z=\bigcap_{k\geq 0}(T^k)^{-1}(\operatorname{im}L).
$$

This subspace is finite-dimensional by the term with $k=0$. It is stable
under $T$, which therefore acts bijectively on it. Injectivity on the ambient
space gives $T^{-1}(Z)\subseteq Z$. Each vector has some iterate in $Z$, so
$Z=X/E$. Taking the image of the dual of $q$ gives the finite-dimensional
annihilator in `finite_tail`.

## Propagation from eigenvectors

`spectral_le` is a separate linear algebra lemma for an endomorphism on a
finite-dimensional invariant subspace $V$. Suppose that for $|c|\leq r$,
membership of $(T-c)x$ in a subspace implies membership of $x$, for $x\in V$.
Suppose also that $T-c$ is injective on $V$ for $|c|>r$. Each generalized
$c$-eigenvector in $V$ then belongs to the subspace by induction on the
annihilating power, or is zero in the second case. The spanning assertion
`Module.End.iSup_maxGenEigenspace_eq_top` over $\mathbb C$ proves the
inclusion of all of $V$.
