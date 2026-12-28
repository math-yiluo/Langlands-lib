# The degree-one cokernel over a splitting field

Let $E/F$ be a finite Galois extension inside $\bar F$. At level $i$,
assume the fixing subgroup of $E$ is contained in the open normal subgroup
of that level. Write $\Gamma=\operatorname{Gal}(\bar F/F)$, $J_E$ for the
idèles and $C_E$ for the idèle classes, both with action by restriction to
$E$. Write $X\subset Y$ for the relation and permutation lattices of the
resolution. This module describes the cokernel of the degree-one comparison
of Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.5, using the ordinary groups of $E$.

`equivMaps` realizes equivariant homomorphisms from an additive lattice to
a multiplicative group as a subgroup of the product indexed by the lattice.
In particular, `relationIdeles` represents $\operatorname{Hom}_\Gamma(X,J_E)$
and `permClasses` represents $\operatorname{Hom}_\Gamma(Y,C_E)$.
`ideleC` sends an element of the first group to the cokernel by extending
idèles to geometric units and taking the class of the resulting invariant
point. `ideleC_surjective` and `ideleC_eq_one_iff` identify the cokernel with
the image of $\operatorname{Hom}_\Gamma(X,J_E)$ in
$$
 \operatorname{Hom}_\Gamma(X,C_E)\big/
 \operatorname{res}\operatorname{Hom}_\Gamma(Y,C_E).
$$

## Proof

An invariant geometric point is an equivariant map on $X$. Since the fixing
subgroup acts trivially on $X$, every value is fixed and hence comes from
an idèle of $E$ by `exists_upIdele`. Injectivity and equivariance of
`upIdele` give the homomorphism and action laws for the descended values.
This proves `realizeU_surjective`. The projection `fixedC` is surjective,
so the composite `ideleC` is as well.

By `fixedC_eq_one_iff_extension`, triviality in the cokernel is equivalent
to extension of the class map to an equivariant map on $Y$ with values in
geometric idèle classes. The fixing subgroup acts trivially on $Y$, so
`exists_upClass` descends each of those values to $C_E$. Injectivity and
equivariance of `upClass` again give the required laws and the restriction
identity on $X$. Conversely an extension with values in $C_E$ composes
with `upClass` to give a geometric extension.

For two levels over the same field, `restrictIdeles` precomposes with the
inflation of relations. This agrees on cocycle representatives with the
transition on the second torus and therefore induces `downC_ideleC`.
