# Sections of the normalization quotient on an affine scheme

For an affine morphism $\xi:Z\to Y$ with $Y$ affine, `functionClass`
sends a regular function on $Z$ to its class in the global sections of
the sheaf cokernel of $\mathcal O_Y\to\xi_*\mathcal O_Z$. This is the
local calculation required to compare the sheaf quotient in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Corollary 4.9.4,
printed p. 70, with a quotient of rings on a formal disc. The construction
works whether or not $\xi$ is a normalization.

`functionClass_exact` uses exactness of sections of quasi-coherent
modules over an affine open. `functionClass_surjective` uses the
surjectivity of sections of the cokernel projection on that open.
`pull_functionClass` evaluates the commutative square for transport of
the cokernel projection on the whole space. Consequently a function
class pulls back to the class of the pulled-back function.

In `Defect.Affine`, let $f:A\to B$ be a homomorphism of commutative
$R$-algebras, with $R$ a $K$-algebra over a field $K$ and compatible
$K$-scalars on $B$. The structural map from $\operatorname{Spec} A$
factors through $\operatorname{Spec} R$. The map `project` associates
a function class to an element of $B$. Naturality of the identification
of a ring with functions on its spectrum proves $K$-linearity and
transfers the kernel computation to the image of $f$. Restricting
scalars on the quotient and applying the first isomorphism theorem
gives `quotientEquiv` from $B/\operatorname{im}f$ to the space of
sections. Here the quotient is a module quotient. `project_natural`
records the formula for pullback along a commuting pair of spectrum
endomorphisms.
