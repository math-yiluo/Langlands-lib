# Arthur's coefficient for an indivisible root

The source is James Arthur, *The local behaviour of weighted orbital
integrals*, Duke Math. J. 56 (1988), §3, printed pp. 236–238,
especially (3.2) and the definition immediately before (3.4).
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, p. 186, and II.1.3, p. 189, denote this number by
$\rho^{\mathrm{Art}}(\beta,u)$. The weight $\omega$ in this construction
is an extremal weight of a representation, distinct from the twisting
character in the orbital integral.

## Rank-one inputs

Fix an indivisible root $\beta$ of $A_M$ and a unipotent $u\in M$.
Use geometric points over a nontrivially normed algebraically closed
extension $K$ of the characteristic-zero local field. Take `G` to be the
group of these points, `M` its Levi subgroup and `N` the opposite
unipotent radical $\overline N_\beta$ in Arthur's rank-one Levi $M_\beta$.
In the application to a Jordan decomposition the ambient reductive group
is the semisimple centralizer and the Levi is its Levi centralizer.
Take `Λ` to be the algebraic representation for the weight $\omega$ of
p. 237 on a finite-dimensional normed space, `φ` its nonzero extremal
vector, and `βv` the coroot with $\omega(\check\beta)>0$.

Choose a cocharacter `ν` of $A_M$ with $\beta\circ\nu(z)=z^d$ for
some nonzero integer $d$. The functions in the rank-one calculation
factor through $A_M/A_{M_\beta}$. Along $a=\nu(z)$, the parameter
$a^\beta-a^{-\beta}$ becomes $z^d-z^{-d}$, with derivative $2d\ne0$
at $1$. Thus its vanishing order is one. Measuring a pole in $z-1$
introduces no factor of $d$.

## Formula

For $u'=mum^{-1}$ and $v\in\overline N_\beta$ the definition
`ArthurRho.conjugator` chooses $n\in\overline N_\beta$ solving

$$
a(u'v)=n^{-1}(au')n .
$$

At regular rank-one points the solution is unique by the inversion
in §3, pp. 236–237. `ArthurRho.orbitVector` evaluates
$f_{m,v}(z)=\Lambda(n^{-1})\phi$. Only the punctured germ at one is
used. The value assigned when $z=0$ and any choices at the singular
point do not enter the pole order.

`ArthurRho.poleIndex` takes the nonnegative part of the negative
meromorphic order at one, counting an identically zero germ as zero.
`ArthurRho.poleIndices` varies $m$ and $v$ over the indicated groups.
The resulting definition is

$$
\operatorname{rhoArt} =
\frac{\sup_{m,v}\max(0,-\operatorname{ord}_{1}f_{m,v})}
     {\omega(\check\beta)} .
$$

Arthur expands in $(a^\beta-a^{-\beta})^{-k}$ with polynomial
coefficients $c_k$ on the class times $\overline N_\beta$. There is
a uniform upper bound on positive exponents, and $c_0$ has component
one along the extremal vector. The largest $k$ for which $c_k$ does
not vanish identically is therefore nonnegative. It is realized at a
geometric point where that coefficient is nonzero. This explains the
supremum over the whole geometric orbit and the use of natural numbers.
No factor $1/2$ occurs in this coefficient. The halving in MW II.1.2
applies to the spectral parameter of the chamber product.

The Lean operations have general group and normed-space domains. Their
interpretation above requires the indicated geometric inputs, including
meromorphicity and bounded pole orders. The total operations use the
Mathlib conventions of order zero for a nonmeromorphic germ and natural
supremum zero for an unbounded set. The definitions alone make no
assertion of boundedness, independence of the choices or agreement
with the Laurent coefficients for a given group.
