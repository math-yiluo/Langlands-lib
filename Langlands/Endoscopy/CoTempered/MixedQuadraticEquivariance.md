# Quadratic Galois equivariance on local L-parameters for the general linear group

`QuadraticLClassEquivarianceStatement` states the compatibility of a full geometric
correspondence with the nonidentity automorphism of a quadratic extension of
$p$-adic fields. This module only states the compatibility.

Let $s$ be a `QuadraticWeilLift F E` and $\sigma$ a nonidentity continuous
$F$-automorphism of $E$ satisfying $\sigma^2=1$. Write $\alpha$ for
`MixedOperators.GeometricColumn.conjugation s` on the standalone Weil group of $E$.
Under `standaloneWeilEquiv F E`, this sends $x$ to $s.w^{-1}x\,s.w$
by `QuadraticWeilLift.standaloneWeilEquiv_conjugation`. The corresponding Galois
element acts on $E$ by $\sigma$ by `QuadraticWeilLift.galoisElement_apply`.

For any positive $N$ and L-parameter $\phi$ for $\mathrm{GL}_N(E)$, put
$\phi^\sigma(w,b)=\phi(\alpha(w),b)$, leaving the Deligne factor alone.
Given any `IsFullCorrespondence` $c$ over $E$, take irreducible admissible
representatives $A,B$ of the images of $\phi,\phi^\sigma$ under
`GLNormalization.onLClasses` for $c$. The conclusion is an equivalence of
$A\circ\operatorname{entrywiseAut}(\sigma)$ with $B$. There is no restriction on
monodromy, temperedness or self-duality. The correspondence here uses geometric
normalization throughout.

This is an internal formulation of the naturality needed in
`ConjugateSelfDualTwistStatement`. Its mathematical origin is the description of a
full correspondence by assembly from the supercuspidal correspondence
(`MixedOperators.assemblyOfFull`). On the initial Weil classes of the special blocks,
`Henniart.Extension.galoisConjugate_of_isSupercuspidalCorrespondence` gives
Galois equivariance for the cyclic step `s.cyclicStep`. To pass to all parameters one
must also transport the block decomposition and Langlands heads. Conjugation preserves
the Weil norm and hence the twists in each block. On the group side field pullback
preserves the standard parabolics and their moduli, so it carries normalized induction
and its distinguished quotients to the corresponding constructions for the pulled-back
cuspidals. These are the additional compatibilities needed to obtain the stated result
by assembly.
