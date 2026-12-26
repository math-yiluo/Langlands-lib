# Torus pairs over a number field and its completions

In Kaletha, *Global rigid inner forms and multiplicities of discrete
automorphic representations*, §3.7, pp. 44–47, the torus category has
objects $[Z\to S]$ with $Z$ a finite subgroup of the torus $S$. We use the
local `Rigid.TorusObject` presentation with a specified quotient
$q:S\to\bar S$ and inclusion $z:Z\to S$. In this presentation
`IsTorusPair` asks for the two tori, finiteness of $Z$, a monomorphism
$z$, and exactness
$$
1\to Z(A)\to S(A)\to\bar S(A)\to 1
$$
over every algebraically closed extension $A$ of the field in the same
universe. This is the geometric point formulation of the quotient
condition in characteristic zero. In particular `IsTorusPair.global`
specializes the condition to the algebraic closure of the global field.

`completedPair` pulls back the entire diagram to $F_v$. The inclusion is
precisely `atCompletion v z` used for localization of cohomology, and the
quotient map is `completionMap v q` used for localization of cocharacters.
`completedPair_valid` proves the local `Rigid.TorusObject.IsValid` condition
from validity tested over $\overline{F_v}$ as an extension of $F$.
Pullback preserves the tori, the monomorphism and finiteness. For geometric
exactness, the base change equivalences on points commute with both maps
by `baseChange_target` in [SchemeLocalization](SchemeLocalization.md),
so transport along these equivalences preserves surjectivity and identifies
the kernel with the image of the pulled back subgroup. Applying this to a
global pair gives `IsTorusPair.local` at every place, as needed for the
second diagram of Theorem 3.7.3.
