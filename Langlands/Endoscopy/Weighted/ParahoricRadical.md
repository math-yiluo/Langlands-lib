# The unipotent change of variables for a smooth integral model

`ParahoricRadicalStatement` is the change of variables from (7) to (8) in
J.-L. Waldspurger, *Endoscopie et changement de caractéristique. Intégrales
orbitales pondérées*, §5.3, p. 1790. It isolates the smooth model with an
integral cocharacter that is relevant at a parahoric. In the notation of
that calculation the ambient group is $L_d$, the Levi is $L'_d$, the
unipotent radical is $U'_d$ and the compact subgroup is $L_{d,v'}$.

Let $G$ be connected reductive over a nonarchimedean local field $F$,
with a smooth affine integral model $M$. For an integral cocharacter
$\chi$ of $M$ write $L$ for the centralizer of its generic fibre and $U$
for the associated dynamic unipotent subgroup. Write $e$ for the
inclusion of Lie algebras `leviLie M χ` and $\mathfrak u$ for the image
`unipotentLie M χ` of the tangent map of the unipotent inclusion.
Take $z\in\operatorname{Lie}(L)(F)$ such that the full scheme centralizer
of $e(z)$ is a maximal torus in $G$.

Use Haar measures $du$ on $U(F)$ and $dn$ on $\mathfrak u$ with
\[
 \operatorname{vol}_{du}(U(F)\cap M(\mathcal O_F))=
 \operatorname{vol}_{dn}(\mathfrak u\cap\operatorname{Lie}(M)(\mathcal O_F))=1.
\]
This fixes the common scale left free on p. 1790. Here the two integral
subsets come from `M.integralPoints` and `RationalLie.lattice M`.
For every $l\in L(F)$ put $Z=e(\operatorname{Ad}(l^{-1})z)$. The
statement asserts that $N(u)=\operatorname{Ad}(u^{-1})Z-Z$ is a continuous
bijection from $U(F)$ onto $\mathfrak u$, and that for all nonnegative
extended real measurable functions $f$ on the ambient Lie algebra,
\[
 \int_{U(F)} f(N(u))\,du =
 \frac{\Delta^L(z)^{1/2}}{\Delta^G(e(z))^{1/2}}
 \int_{\mathfrak u} f(n)\,dn .
\]
The square roots are `lieDiscriminantFactor` with the residue-normalized
absolute value. In (7) the test on the radical is evaluated after adding
$Z$. The formula uses the original $z$ in the ratio, independent of $l$,
so the ambient discriminant prefactor is replaced by the Levi prefactor.
The statement allows any smooth model equipped with the cocharacter.
Identifying its integral subsets with the parahoric and the depth-zero
lattice in a particular realization is a separate geometric step.
