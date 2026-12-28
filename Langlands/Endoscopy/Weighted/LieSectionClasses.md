# Rational classes of tangent vectors and sections

The lemmas in `Weighted.LieSection` compare rational orbit classes for the
coordinate change used in `Ngo.lieSectionEquiv`.

## Transporters

Suppose $G$ acts on $X$ and $Y$, both also acted on by $\Gamma$, and
$\Gamma$ acts by automorphisms of $G$. Let $x,y$ be fixed by $\Gamma$.
Assume an injection $f:X\to Y$ intertwines each of the two actions and
sends $x$ to $y$. Then $g x$ is fixed precisely when $g y$ is fixed.
The same argument with $r\in G^\Gamma$ shows that $r b x=a x$ if and
only if $r b y=a y$. Thus the two sets of transporters use the same
underlying group elements and the two rational equivalence relations agree.

`classes` maps a class using its chosen transporter. The two equivalences
above give injectivity and surjectivity, the latter by starting from a
transporter on the target side. Pulling the original representatives along
the inverse bijection then supplies representatives with identical values
in $G$. The proof only uses injectivity on the ambient spaces because the
image contains the whole orbit of $y$.

## Affine charts

For an affine group over a field $F$ and a field extension $L/F$, `chart`
sends a tangent vector over $L$ to its `vectorPoints` morphism followed by
the canonical isomorphism to the chosen relative Lie scheme. Cancellation
gives injectivity. Naturality for maps of coefficient algebras gives
Galois equivariance, and `relativeVectorAffine` gives equivariance for the
adjoint action. Finally `chart_extend` applies naturality to $F\to L$.
On underlying scheme maps the identification of the self-coefficient test
with the identity test leaves the section unchanged. Consequently extension
of the vector gives precisely the pullback of `lieSectionEquiv` by the
section projection. These facts allow `classes` to be used with the full
geometric group of coefficient points.
