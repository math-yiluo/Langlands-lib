# Descent of the normalized twist to the Arthur quotient

`Langlands.Endoscopy.arthurQuotient` proves the quotient step of
[Arthur's extension](ArthurExtensionStatement.md), formulated there as
`ArthurQuotientStatement`. Write $T$ for the operator of the given
`WhittakerTwist` on $I$. Its twisted intertwining law and the assumed
identity $T^2=1$ are the only properties of the normalized operator needed
for descent.

Let $q:I\to\pi$ be the surjective intertwiner and $S$ the given twisted
linear equivalence on $\pi$. The composite $f=S^{-1}qT$ is an ordinary
intertwiner. Indeed,

$$
S f I(g)=q T I(g)=\pi(\theta g)qT=S\pi(g)f,
$$

and $S$ is injective. By the multiplicity-one hypothesis every ordinary
intertwiner is a scalar multiple of $q$, so $f=a q$ for some $a\in k$.
Applying $S$ gives $Aq=qT$ for the linear map $A=a S$. In particular,
$T$ preserves $\ker q$.

For each $y=q x$ we have $A^2 y=q(T^2 x)=y$. Surjectivity makes this an
identity on the whole quotient, so `LinearEquiv.ofInvolutive` gives a
linear equivalence with inverse $A$ itself. This argument requires no
division by $a$ and includes the zero quotient. The twisted intertwining
law for $A$ follows by scaling the one for $S$.

Apply multiplicity one again to write an arbitrary intertwiner $r=b q$.
Linearity gives $Ar=b A q=b q T=rT$. Finally, any other such operator
$B$ satisfies $B(q x)=q(T x)=A(q x)$ for all $x$, so surjectivity of $q$
forces $B=A$.
