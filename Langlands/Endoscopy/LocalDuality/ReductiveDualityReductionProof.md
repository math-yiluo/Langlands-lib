# The reductive class map and the characters of local cohomology

`Langlands.Endoscopy.LocalDuality.reductiveDualityReduction` proves
[`ReductiveDualityReductionStatement`](ReductiveDuality.md). Its four
hypotheses are [component duality](Components.md), [torus duality](TorusDuality.md),
the [natural reductive invariant](ReductiveInvariant.md) and
[its surjectivity for quasi-split groups](EllipticProjection.md).

Let $F$ be a nonarchimedean local field of either characteristic, $K$ a
separable closure and $\Gamma=\operatorname{Gal}(K/F)$. For a quasi-split
reductive group $G$ over $F$, write $X_G=H^1(F,G)$ for the pointed set of
classes admitting a locally constant representative. Put
$$
M=\pi_1(G), \qquad A_G=(M_\Gamma)_{\mathrm{tors}}, \qquad
C_G=\pi_0\bigl(\operatorname{Hom}(M,\mathbb C^\times)^\Gamma\bigr).
$$
The proof writes $A_G$ multiplicatively.

## The bijection and its normalization

For each $x\in X_G$, `classMap_of_invariant` chooses the unique $a\in A_G$
related to $x$ by `HasReductiveInvariant`. The separation clause of
`ReductiveInvariant` makes the resulting function injective. Given $a$,
`ReductiveSurjectivity` supplies a related $x$, and uniqueness of the
invariant at $x$ shows that the function takes $x$ to $a$. This gives a
bijection $d\colon X_G\to A_G$. The same uniqueness at each $x$ determines
$d$ among all bijections satisfying `IsReductiveClassMap`.

To identify the neutral class, `neutral_iff_of_torus` uses the maximal torus
$i\colon T\hookrightarrow G$ in `chosenChoice`. Torus duality supplies a
normalized multiplicative class map $\delta$ for $T$. By the torus clause
of `ReductiveInvariant`, the invariant of $1\in H^1(F,T)$ is the image of
$\delta(1)$ under `torusToReductive`, hence is $1$. Naturality along $i$
then gives $d(i_*1)=1$. On cocycles, the map on geometric points sends
every value of the constant unit cocycle to the identity. Thus $i_*1$ has
underlying class `TwistedConjugacy.neutral`. Injectivity of $d$ and equality
of subtype elements with equal underlying classes give the equivalence
$$
 x\text{ is neutral}\quad\Longleftrightarrow\quad d(x)=1.
$$

## Component duality and transport of characters

In `dualityAt_of_invariant`, `isSplitTorus_baseChange_of_isSepClosure`
shows that $T_K$ splits. Its cocharacter lattice is finitely generated
by `IsSplitTorus.finite_cocharacterLattice`. The quotient projection onto
$M$ is surjective, so $M$ is finitely generated as well. This argument
allows torsion in $M$. Applying `ComponentDualityStatement` to
`fundamentalGroupGalois` gives finiteness of $A_G$ and $C_G$, and an
isomorphism $r\colon C_G\simeq\operatorname{Hom}(A_G,\mathbb C^\times)$.
The injection $d$ into $A_G$ gives finiteness of $X_G$.

For any such $d$, `d.commGroup` transports the abelian group law to $X_G$,
so `d.mulEquiv` is multiplicative. Composing $r$ with precomposition by
$d$ gives the character isomorphism $e$. For a fixed character $\kappa$
of $M$, the defining property of $r$ yields
$$
 e([\kappa])(x)=r([\kappa])(d(x))=\bar\kappa(d(x)),
$$
where $\bar\kappa$ is the descent to coinvariants restricted to $A_G$.
Every component has a representative $\kappa$, so this equation determines
$e$ by extensionality on components and then on classes.

## Naturality of the group law

For a homomorphism $f\colon G\to H$ between quasi-split groups, take any
class maps $d_G,d_H$ satisfying the graph condition. Write $A(f)$ for
`reductiveClassesMap`, the homomorphism induced on torsion coinvariants.
By naturality of the invariant, both sides of
$$
 d_H(f_*x)=A(f)(d_G(x))
$$
are invariants of $f_*x$. Uniqueness gives the equality. Applying it to
$xy$, $x$ and $y$ and using multiplicativity of $d_G$, $A(f)$ and $d_H$
gives $d_H(f_*(xy))=d_H(f_*x\,f_*y)$. In `naturality_of_invariant`,
injectivity of $d_H$ now gives the claimed preservation of multiplication.
