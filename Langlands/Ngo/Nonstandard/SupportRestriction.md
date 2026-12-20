# Restricting the support theorem to the good locus

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.8.3 asserts full support for a geometric simple stable factor on the pointed anisotropic space if its support meets the good locus. The extension step of §8.8.6 needs control of factors on the good locus itself. Here `FullSupportMeeting` expresses the support conclusion on an ambient scheme. We prove how to apply it after restriction and descent. Establishing this support hypothesis for the Hitchin fibration remains a separate geometric assertion.

## Lifting a simple factor

Let $J:C\to D$ be a functor between abelian categories with adjoints $L\dashv J\dashv R$. Assume the unit for $L\dashv J$ and the counit for $J\dashv R$ are invertible. Suppose $C$ satisfies `LengthInduction`. Given a subobject $A\hookrightarrow JK$ with a simple quotient $A\twoheadrightarrow S$, `lift_simple_subquotient` constructs a simple subquotient $T$ of $K$ such that $JT\simeq S$.

Take the image $B\subseteq K$ of the adjoint map $f:LA\to K$. The composite $A\to JLA\to JB$ is epic since $J$ preserves epimorphisms. It is monic because it composes to the given monomorphism into $JK$. Using this isomorphism, transpose $JB\twoheadrightarrow S$ to $g:B\to RS$. Put $M=\operatorname{im}(g)$. The map $JM\to JRS\to S$ is monic since $J$ preserves monomorphisms. It is epic by the factorization of $JB\to S$. Thus $JM\simeq S$, so $M$ is nonzero.

Take a simple quotient $M\twoheadrightarrow T$ by [length induction](Boundary.md). If $JT$ were zero, adjunction would force the epimorphism $LA\to B\to M\to T$ to vanish. Thus $JM\to JT$ is an epimorphism from a simple object to a nonzero object and is invertible. This gives the required quotient of $B$.

## Support and length on an open

Let $j:U\to X$ be an open immersion with $X$ of finite type over a finite field or the algebraic closure of a finite field, with characteristic different from the coefficient prime. Suppose the perverse heart on $X$ satisfies `LengthInduction`. Restriction has the adjoints used above by `openIntermediate`. A perverse object restricts to a nonzero object precisely when its closed support meets the open. Indeed the nonzero locus meets an open if its closure does. Moreover the closed support of the restriction is the preimage of the closed support, since preimage under an open continuous map commutes with closure.

It follows by lifting each simple factor that `FullSupportMeeting j K` implies `FullSupportFactors` for the restriction. For dense $j$ the converse holds as well. Each simple factor meeting the open restricts to a simple object by the intermediate extension criterion. The resulting full support on $U$ forces its ambient closed support to contain the dense image of $j$.

`lengthInduction_restrict` transfers induction to $U$. Apply induction to the predicate on $X$ obtained by restricting before testing. Simple objects restrict to simple objects or zero, and short exact sequences remain short exact by [GoodOpen](GoodOpen.md). Restriction of intermediate extension is isomorphic to the identity, which yields the assertion for every object on $U$.

## Application to a covering family

`SupportCover` presents each member $Y_i$ of a jointly surjective family over $X$ as an open in an ambient scheme $Z_i$ of finite type over a second field. Pullback to $Y_i$ preserves the heart and each $Y_i$ contains a nonempty open mapping into $U$. A supported lift of $K$ consists, for each $i$, of an ambient object satisfying `FullSupportMeeting` whose restriction is isomorphic to the pullback of $K$.

In `SupportCover.iso_of_supported_lifts`, both fields satisfy the conditions above. Assuming length induction on the $Z_i$, two perverse objects with supported lifts and isomorphic restrictions to $U$ are isomorphic on $X$. We transfer length induction and full support to the $Y_i$. For each object, `SupportCover.noBoundarySubquotients` then applies `noBoundarySubquotients_of_full_support_cover`. The conclusion follows by `iso_on_good_open`. In this application $X$ plays the role of the unpointed good locus and $U$ that of its intersection with the transverse locus.
