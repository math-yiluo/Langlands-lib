# Trace-zero Lie coordinates for anisotropic almost-simple groups

`Langlands.GroupScheme.LocalAnisotropicLieStatement` concerns an affine, simply connected,
almost-simple, anisotropic group $G$ over a nonarchimedean local field $K$. It asks for a
finite separable extension $E/K$, a finite-dimensional central division algebra $D/E$,
and an isomorphism
\[
  i : G \simeq \operatorname{Res}_{E/K}\operatorname{SL}_1(D).
\]
The conclusion includes a compatible $K$-algebra structure on $D$ and a $K$-linear
isomorphism $e$ from $\operatorname{Lie}(G)$ to $\ker(\operatorname{Trd}_{D/E})$.
It specifies the coordinates of each tangent point $x$ explicitly. Apply $i$, extend
scalars to $E$ and evaluate the Weil restriction. The resulting point in the norm-one
group over the dual numbers is $1+\varepsilon\otimes e(x)$. In these coordinates the
Lie bracket is $e([x,y])=e(x)e(y)-e(y)e(x)$.

The statement combines the Weil restriction description of simply connected almost-simple
groups with the classification of absolutely almost-simple anisotropic groups over
nonarchimedean local fields. The split rank formula for Weil restriction supplies
anisotropy over $E$. The Lie algebra assertion comes from differentiating Weil evaluation
and using `CentralSimpleUnits.NormOneLieStatement`. These coordinates identify the vector
space used in the division algebra case of `KottwitzHilbert.TraceDecomposition` and allow
one to transport bracket invariance to that space.
