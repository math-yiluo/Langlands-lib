# Inner forms from projective Galois cochains

`Langlands.Endoscopy.LocalDuality.innerFormTwist` proves `InnerFormTwistStatement`.
It implements the twisting construction of Serre, *Galois cohomology*, I §5.3
and III §1.3, by reduction to finite Galois descent. The extension $K/F$ is a
separable closure. The central map $z:Z\to G$ need only supply witnesses for
the centrality of the defect.

## Descent to a finite extension

Local constancy and compactness give a finite range for $c$ and an open
normal subgroup on whose cosets $c$ is constant. The finite collection of
values is fixed pointwise by another open subgroup, by finite type of $G$.
Choose a finite Galois subextension $E/F$ whose fixing group lies in their
intersection. Descent of each fixed point to $G(E)$ and independence of the
lift of an automorphism of $E$ give a cochain $d$ with
$d(\sigma|_E)_K=c(\sigma)$.

The defect of $d$ extends to the defect of $c$ by compatibility of extension
with conjugation. To show that it belongs to the centre on **all** tests,
pull back any test over $E$ along $\operatorname{Spec} K\to\operatorname{Spec} E$.
On that pullback the required commutation holds by centrality. The projection
is faithfully flat, hence an epimorphism, so commutation holds on the original
test too. No descent of the witnesses in $Z(K)$ is required.

## Recovering the action

`exists_projectiveTwist` constructs the affine group $H$ by finite Galois
descent. Refine its local isomorphism to $K$. Local finite type follows by
transport across the resulting isomorphism and fpqc descent. The local
isomorphism induces $f:G(K)\simeq H(K)$, and naturality on the test given
by each automorphism of $K$ yields
$$
  \sigma f(x)=f(c(\sigma)\,\sigma(x)\,c(\sigma)^{-1}).
$$
Under `baseChangeCoeffEquiv`, the inverse of the recovered scheme isomorphism
induces $f^{-1}$ on points. Applying this inverse to the displayed equality
with $x=f^{-1}(h)$ gives the required formula for the map $H_K\to G_K$.
