# The Killing form pairs opposite unipotent Lie algebras

`LeviKillingPairingStatement` provides, for the actual Lie algebra of a
connected reductive group in characteristic zero, the perfect pairing that the
factorization of the Lie discriminant along a Levi decomposition uses.
Waldspurger, *À propos du lemme fondamental pondéré tordu* (2009), §4.4,
p. 146, computes the Jacobian of the change of variables $u\mapsto N$ as
$|D^{L_{sc}}(X_{SC})|^{1/2}|D^{G_{SC}}(X_{SC})|^{-1/2}$. Comparing the two
discriminants requires the relation
$\det(\operatorname{ad}Z|_{\bar{\mathfrak u}})=(-1)^{\dim\mathfrak u}
\det(\operatorname{ad}Z|_{\mathfrak u})$ for $Z$ in the Levi Lie algebra, and
`LeviDiscriminantStatement` (module
`Langlands.Endoscopy.Weighted.LeviDiscriminant`) derives it from an
$\operatorname{ad}Z$-invariant bilinear form that pairs $\mathfrak u$ and
$\bar{\mathfrak u}$ perfectly. The Killing form is such a form.

## Statement

Let $F$ be a field of characteristic zero and $G$ a connected reductive group
over $F$ (a `GroupScheme` over `Spec F` with affine total space and affine
structure morphism, satisfying `GroupScheme.IsConnectedReductive`). Let $\nu$
and $\mu$ be cocharacters $\mathbb G_m\to G$ with
$\mu$ = `GroupScheme.Dynamic.oppositeCocharacter ν`, that is
$\mu(t)=\nu(t^{-1})$. The opposite cocharacter enters as a second variable
$\mu$ with an equation, so that the statement applies to any cocharacter that
equals $\nu^{-1}$, such as the generic cocharacter of the opposite of an
integral cocharacter.

Write $\mathfrak g$ = `RationalLie.Space G` for the Lie algebra of $G$, with
its Killing form $\kappa(a,b)=\operatorname{tr}(\operatorname{ad}a\circ
\operatorname{ad}b)$ (Mathlib's `killingForm F (RationalLie.Space G)`). Let
$\mathfrak u$ be the image in $\mathfrak g$ of the Lie algebra of the
unipotent group $U_G(\nu)$, that is the range of the differential
`GroupScheme.Lie.targetMapLinear` of the inclusion
`GroupScheme.Dynamic.Affine.unipotentHom ν`, and let $\bar{\mathfrak u}$ be
the same image for $U_G(\mu)$. The structure morphisms of the two unipotent
schemes are assumed affine (instance binders `IsAffineHom`, under which the
differentials are defined in the Library). Then:

1. if $a\in\mathfrak u$ and $\kappa(a,b)=0$ for all $b\in\bar{\mathfrak u}$,
   then $a=0$;
2. if $b\in\bar{\mathfrak u}$ and $\kappa(a,b)=0$ for all $a\in\mathfrak u$,
   then $b=0$.

These are, with $B=\kappa$, $n=\mathfrak u$ and $\mathrm{nBar}=\bar{\mathfrak
u}$, the two pairing hypotheses of `LeviDiscriminantStatement`. Its remaining
hypothesis on $B$, that $\operatorname{ad}x$ is skew for $\kappa$, is the
invariance of the Killing form (Mathlib's
`LieModule.traceForm_apply_lie_apply'`, with the finite dimensionality of the
Lie algebra from the Library instance
`Langlands.GroupScheme.Lie.finiteDimensional_lieKernel`), and is not repeated
here.

## Mathematical justification

The cocharacter $\nu$ makes $\mathbb G_m$ act on $\mathfrak g$ through the
adjoint representation, so $\mathfrak g=\bigoplus_{n\in\mathbb Z}\mathfrak g_n$.
By the dynamic method (Conrad–Gabber–Prasad, *Pseudo-reductive groups*, 2nd
ed., Prop. 2.1.8(1), source `conrad-gabber-prasad-2015-pseudo-reductive`;
in the Library, `Langlands.GroupScheme.dynamicLie`)
$\mathfrak u=\bigoplus_{n>0}\mathfrak g_n$ and, as $\mu=\nu^{-1}$,
$\bar{\mathfrak u}=\bigoplus_{n<0}\mathfrak g_n$.

Since each $\operatorname{Ad}(\nu(t))$ is a Lie algebra automorphism, it
preserves $\kappa$, so $\kappa(\mathfrak g_n,\mathfrak g_m)=0$ unless
$n+m=0$. In characteristic zero the Lie algebra of a connected reductive group
is reductive (the Library's
`Langlands.GroupScheme.Lie.hasCentralRadical_of_isConnectedReductive`):
$\mathfrak g=\mathfrak z\oplus[\mathfrak g,\mathfrak g]$ with $\mathfrak z$ the
centre and $[\mathfrak g,\mathfrak g]$ semisimple. The Killing form vanishes on
$\mathfrak z$ and restricts to the Killing form of $[\mathfrak g,\mathfrak g]$,
which is nondegenerate by Cartan's criterion (Humphreys, *Introduction to Lie
Algebras and Representation Theory*, §5.1, Theorem, stated there over an
algebraically closed field of characteristic zero; it applies over $F$
because in characteristic zero semisimplicity is preserved by extension of
scalars to an algebraic closure and the Killing form commutes with it; source `humphreys-1972-introduction-lie-algebras-full`); so the
radical of $\kappa$ is $\mathfrak z$. The centre lies in weight $0$: the derivative of the action of
$\nu$ is $\operatorname{ad}(d\nu(1))$, which kills $\mathfrak z$, and in
characteristic zero a vector of weight $n$ killed by it has $n=0$.

Now let $a\in\mathfrak u$ be orthogonal to $\bar{\mathfrak u}$. By the weight
orthogonality it is also orthogonal to $\bigoplus_{n\ge0}\mathfrak g_n$, hence
to all of $\mathfrak g$, so $a\in\mathfrak z\cap\mathfrak u\subseteq
\mathfrak g_0\cap\mathfrak u=0$. The second assertion is symmetric.

In positive characteristic the Killing form can be degenerate on these
subspaces, which is why the statement assumes characteristic zero, the
setting of Waldspurger's paper.
