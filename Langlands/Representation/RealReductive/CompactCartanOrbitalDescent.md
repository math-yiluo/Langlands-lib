# Descent of the compact Cartan integral

This module compares the two Weyl denominator conventions in the identity
limit of Wallach, *Real Reductive Groups I*, §§7.5.4 and 7.6.1. Suppose
$E$ is smooth and satisfies `AgreesWithCompactCartanIntegral` for a positive
system $\Delta$ on a compact Cartan of a connected group. Put
$s=(-1)^{|\Delta|}$, $F=sE$ and $p(X)=e^{\rho(X)}F(X)$.

`AgreesWithCompactCartanIntegral.descend` constructs a continuous function
$\varphi$ on the compact Cartan subgroup with $p=\varphi\circ\exp$. Indeed,
$$
 \prod_{\alpha\in\Delta}(1-e^{\alpha(X)})
 =s e^{2\rho(X)}\prod_{\alpha\in\Delta}(1-e^{-\alpha(X)}).
$$
The product formula follows by factoring out $-e^{\alpha(X)}$ from each
factor. Thus on regular exponentials $p$ equals the left product times the
full conjugation integral. Each root exponential depends only on the group
element, by its action on a nonzero root vector. This gives invariance under
all periods on the regular locus. For a fixed period, continuity and the
density in `weylDiscriminant_cartanExponential` extend the identity to the
whole algebra. Exponentiation is a continuous surjective homomorphism from
a σ-compact vector group onto a compact Hausdorff group, hence an open map.
This proves continuity after descent. Consequently $F(X)=e^{-\rho(X)}
\varphi(\exp X)$ holds even over singular group elements.

`coroot_derivatives_const_mul` moves a constant through a word of coroot
derivatives by induction, including the empty word. `exists_positiveSystem_word`
chooses a regular exponential using the same density. Its logarithm is regular
as a Lie algebra element since no nonzero root vector is fixed. The resulting
positive roots form a finite set and its list enumerates them without repeats.
