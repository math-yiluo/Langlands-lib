# Proof of the fixed-to-quotient torus calculation

`Langlands.Endoscopy.Weighted.diagramTorus` proves
[`DiagramTorusStatement`](DiagramTorus.md), the lattice calculation behind the
inverse of the map from $T^{\theta,0}$ to $T_{/\theta}$ in J.-L. Waldspurger,
*À propos du lemme fondamental pondéré tordu*
(`waldspurger-2009-twisted-weighted-fl`), §5.3 p. 151. The proof uses only the
four clauses of `DiagramTorusQuotient` and the fact that the cocharacter
lattices of a `BasedDatum` are free $\mathbb Z$-modules. The coefficient ring
$k$ ranges over commutative rings in the universe `u` of the statement and need
not be flat over $\mathbb Z$.

Write $L=D.Y$, $L'=D'.Y$, $s$ for `diagramTwist θ` and

$$
N=\sum_{i=0}^{n-1}s^i ,
$$

which is `diagramNorm θ n`. The private endomorphism `normEnd θ n` is the same
map as an element of `Module.End ℤ L`, built from powers of
$s$ as a linear map (`normEnd_apply`).

## Facts on the lattice $L$

1. **$\pi$ is $s$-invariant.** The kernel clause with $m=1$ shows
   $\pi(y-sy)=0$, so $\pi s=\pi$ (`map_twist`). By induction $\pi s^i=\pi$,
   hence $\pi(Nx)=n\,\pi(x)$ (`map_diagramNorm`).
2. **The image of $N$ is fixed.** We have $sNx=\sum_{i<n}s^{i+1}x$. The two
   expansions of $\sum_{i\le n}s^ix$ by its last and by its first term
   (`Finset.sum_range_succ`, `Finset.sum_range_succ'`) differ by
   $s^nx-x=0$, so $sNx=Nx$ (`twist_diagramNorm`). Since also $Ns=sN$
   (`diagramNorm_twist`), $N(y-sy)=sNy-sNy=0$ (`diagramNorm_sub_twist`).
3. **$N$ kills $\ker\pi$.** If $\pi x=0$, the kernel clause gives $m>0$ and
   $y$ with $mx=y-sy$. Then $m\,Nx=N(y-sy)=0$, and $Nx=0$ because $L$ is
   torsion free (`diagramNorm_of_ker`, `eq_zero_of_nsmul`, the latter using
   `Module.IsTorsionFree ℤ L` for the free module $L$).
4. **$N$ on fixed vectors.** If $sx=x$ then $s^ix=x$ for all $i$, so
   $Nx=n\,x$ (`diagramNorm_of_fixed`).

## The integral assertions

*Injectivity on $L^s$.* If $x,x'$ are $s$-fixed with $\pi x=\pi x'$, then
$z=x-x'$ is $s$-fixed and lies in $\ker\pi$. By facts 3 and 4,
$n\,z=Nz=0$, so $z=0$ since $n>0$.

*The image contains $nL'$.* Given $y'\in L'$, choose $x$ with $\pi x=y'$.
Then $Nx$ is $s$-fixed by fact 2 and $\pi(Nx)=n\,y'$ by fact 1.

## Descent of the norm to $L'$

The lattice $L'$ is free, hence projective, so
`Module.projective_lifting_property` gives a $\mathbb Z$-linear section
$\sigma$ of $\pi$. Put $N'=N\sigma$. For every $x$, $\pi(\sigma\pi x-x)=0$, so
fact 3 gives $N'\pi x=Nx$, that is $N'\circ\pi=N$ (`exists_descent`). For
$y'=\pi x$ this yields $sN'y'=sNx=Nx=N'y'$ and $\pi N'y'=\pi Nx=n\,y'$. Since
$\pi$ is surjective,

$$
s\circ N'=N',\qquad \pi\circ N'=n\cdot\mathrm{id}_{L'} .
$$

## After base change

Let $k$ be a commutative ring in which $n$ is a unit, and write $f_k$ for
`f.baseChange k`. Functoriality (`LinearMap.baseChange_comp`) turns
$N'\circ\pi=N$ into $N'_k\circ\pi_k=N_k$. Base change is additive and
multiplicative on endomorphisms (`LinearMap.baseChangeHom`,
`LinearMap.baseChange_pow`), so $N_k=\sum_{i<n}s_k^{\,i}$
(`normEnd_baseChange`). Hence $N_kx=n\,x$ for **every** $s_k$-fixed
$x\in k\otimes_{\mathbb Z}L$, not only for those coming from $L^s$
(`normEnd_baseChange_of_fixed`).

*Every inverse is a left inverse of $\pi_k$ on fixed vectors.* Let $j$ satisfy
`IsDiagramInverse`, so $s_kj=j$ and $\pi_kj=1$. For $s_k$-fixed $x$ put
$z=j(\pi_kx)-x$. Then $s_kz=z$ and $\pi_kz=\pi_kx-\pi_kx=0$, so

$$
n\,z=N_kz=N'_k(\pi_kz)=0 ,
$$

and $z=0$ because $n$ is a unit in $k$. Thus $j(\pi_kx)=x$, which is the last
clause of the statement.

*Existence.* Put $j_0=n^{-1}N'_k$. Base change of $s\circ N'=N'$ gives
$s_kj_0=j_0$. Base change of $\pi\circ N'=n\cdot\mathrm{id}$
(`LinearMap.baseChange_smul`, `LinearMap.baseChange_id`) gives
$\pi_kj_0=n^{-1}n=1$.

*Uniqueness.* If $j$ is an inverse and $y\in k\otimes_{\mathbb Z}L'$, then
$j_0y$ is $s_k$-fixed and $\pi_k(j_0y)=y$, so the previous paragraph gives
$jy=j(\pi_k(j_0y))=j_0y$.

*The lift formula.* For $x\in L$, the vector $1\otimes Nx$ is $s_k$-fixed by
fact 2, and $\pi_k(1\otimes Nx)=1\otimes n\,\pi x=n\,(1\otimes\pi x)$ by fact 1.
Applying $j$ and the fixed-vector property gives

$$
n\,j(1\otimes\pi x)=1\otimes Nx .
$$
