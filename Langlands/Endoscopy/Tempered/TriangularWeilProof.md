# Cancellation of the two opposite summands

`Langlands.Endoscopy.Tempered.triangularWeil` proves `TriangularWeilStatement`,
the reduction to the torus in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.5, p. 190:
there $\mathfrak u\oplus\overline{\mathfrak u}$ is an orthogonal sum of hyperbolic
planes, so $\gamma(\mathfrak g(F),\beta,\psi_F)=\gamma(\mathfrak t(F),\beta,\psi_F)$.
The Lean proof follows that argument, with the hyperbolic planes made explicit in
coordinates.

## The expansion of the form

Pull back the given form by the triangular decomposition $e$ and write
$b$ for its restriction to $T$ (`Triangular.toralPart`) and $p$ for the pairing
on $U\times W$ (`Triangular.crossPair`).
Bilinearity, symmetry and the two vanishing conditions give
$$
\beta(e(t,u,w),e(s,y,z))=b(t,s)+p(u,z)+p(y,w).
$$

## Perfection and nondegeneracy

If a vector annihilates the opposite summand under $p$, the expansion shows that
its image under $e$ annihilates all of $V$, so it vanishes because $\beta$ has
trivial left radical. This gives injectivity on both sides of $p$, hence
perfection by finite dimensionality. The same argument gives the triviality
of the left radical of $b$.

## Hyperbolic coordinates

Choose a basis of $W$. Let $r_i$ be the values of $p(u,-)$ on that basis
and $s_i$ the coordinates of $w$. Since the pairing is perfect,
$(u,w)\mapsto(r,s)$ is a linear isomorphism, and $p(u,w)=\sum_i r_is_i$. Put
$x=(r+s)/2$ and $y=(r-s)/2$. These variables recover $r=x+y$ and $s=x-y$,
so $p(u,w)=\sum_i x_i^2-\sum_i y_i^2$, and the half diagonal becomes
$$
\beta(e(t,u,w),e(t,u,w))/2=b(t,t)/2+\sum_i x_i^2-\sum_i y_i^2.
$$

## The Weil index

The public lemma `Triangular.secondDegree` shows that $x\mapsto\psi(b(x,x)/2)$
is a character of second degree for every symmetric bilinear form $b$ with
trivial left radical on a finite-dimensional space: $b(x,x)/2$ is the quadratic
form whose polar form is $b$, and `isCharacterOfSecondDegree_quadraticForm`
applies. It gives the second-degree property of the toral character. The sum of
squares gives a character of second degree by the diagonal calculation
`isCharacterOfSecondDegree_diagonal` with all coefficients $1$.

The coordinate map $V\to T\times F^n\times F^n$, $e(t,u,w)\mapsto(t,x,y)$, is
linear, hence an additive homeomorphism for the finite-dimensional module
topologies. Transporting the Weil index along it (`weilIndex_comp_addEquiv`)
and applying the product formula `weilIndex_prod` leaves, on the last two
factors, the product of the character $x\mapsto\psi(\sum_i x_i^2)$ and its
complex conjugate. `weilIndex_prod_conj` gives index one for that product,
leaving precisely the toral index.
