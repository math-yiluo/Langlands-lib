# Passing the germ expansion through the invariant recursion

Arthur, *The invariant trace formula I. Local theory*, §2, p. 332 (2.1),
subtracts the proper Levi terms from the weighted orbital integral. On
pp. 333–334 he applies this recursion to the weighted orbital expansion
of *The local behaviour of weighted orbital integrals*, §9, Proposition 9.1,
pp. 267–268, obtaining the invariant expansion (2.5) on p. 334.
These 1988 formulas use $(M,\sigma)$-equivalence, i.e. equality modulo
an orbital integral on $M$ near the semisimple element $\sigma$. In particular
the ordinary orbital integral itself represents zero there. The exact
expansions used in *A stable trace formula III*, §3, (3.3), p. 30, are
attributed there to [A11]. They retain the ordinary diagonal.

`InvariantGermRecursionStatement` states the analogous induction step for
exact expansions with fixed representatives in the Library's source
coordinates. It asserts an equivalence under a common lower recursion
hypothesis. The 1988 equivalence classes alone do not specify these
representatives.

## Coordinates

Fix a characteristic-zero nonarchimedean local field, a source Levi $M$ in
$X$, an `InvariantInputs` record $I$, and germ centres $D,U$ for $M,X$.
Use the source Haar measures and character, the neutral quotient measures and
square-root discriminant normalized evaluations of `Source.normalized`.
The ordinary specialization takes the identity twist and trivial character.
For a compact representative $f$ write $[f]$ for its orbital quotient class.
The data of `InvariantInputs` supply $J$, maps $\phi_l$ to almost compact
classes, lower rows $I^l$ and descent through the invariant kernel. Thus on
geometric inputs $x$ the invariant row satisfies

$$ I(x)([f])=J(x)(f)-\sum_l I^l(x)(\phi_l f). $$

The indices $k,l$ run over the proper ambient Levis containing $M$, including
$M$ when it is proper. For each $k$, choose upper invariant data $A_k$ for
this Levi in $X$ and a linear map $u_k$ from the full source distribution
space to geometric distributions of this Levi. Write $J_k,I_k$ for its raw
and invariant rows. Use the filter `D.near (equisingularSupport L)`.
The lower, raw and invariant expansions allow the neighbourhood to depend
on the test. Decomposing the invariant proper sum requires a
single neighbourhood on which the distributions agree on **all** tests.

## Lower expansion and conclusion

`LowerGermRecursion` requires an assignment $p_k(j)$ of each proper Levi
index $j$ for $A_k$ to an index $l$ for $I$ with the same ambient chart
image. The lower expansion is assumed in compatible coordinates on the
tests actually used by (2.1). For each $l,f$, eventually on geometric $x$,

$$ I^l(x)(\phi_l f)=\sum_k\sum_{j:p_k(j)=l}
 I_k^j(u_k x)(\phi_{k,j}f). $$

Here the inner term uses `A k`'s lower row and almost compact test map.
This premise includes the compatibility of the lower expansions with these
maps. Equality of chart images alone would not supply it.

For a top map $g$ into the ambient orbital dual, `RawOrbitalExpansion`
requires support over the parameter $U.c$ and, for each $f$, eventually on
geometric inputs,

$$ J(x)(f)=g(x)([f])+\sum_k J_k(u_k x)(f). $$

This condition is equivalent to `WeightedExpansion` for $I$ with the same
$g$ and the proper sum `invariantProperTerms` given by $\sum_k I_k u_k$.
If that sum agrees near the centre with $I\circ D.\mathrm{ordinary}+P$,
the condition is also equivalent to `D.Expansion` with middle sum $P$.

The source formulates the raw expansion near a semisimple element on the
regular locus. Here its distributional form on the equisingular filter is
an explicit input to the forward implication. This step constructs neither
the raw coefficients nor the compatible lower expansions. It uses no
stabilization assertion or global comparison.
