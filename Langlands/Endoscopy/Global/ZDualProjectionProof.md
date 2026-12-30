# Extending the dual projection by a Weil section

`Langlands.Endoscopy.Global.Realization.zDualProjection` proves
[`ZDualProjectionStatement`](ZDualProjection.md). The construction implements
the projection to the dual of the kernel torus used in Kottwitz and Shelstad,
*Foundations of twisted endoscopy*, §2.2, p. 21.

## The map and its cocycle law

For an element \(x\) over \(w\), take \(c(x)=x s(w)^{-1}\) in the dual
group. Apply the homomorphism supplied by
[`zProjection`](../TwistedTransferFactor/ZProjectionProof.md) to \(c(x)\).
Its values are characters of the algebraic fundamental group of \(Z\).
To evaluate them on cocharacters of \(Z\), `index` uses the inverse of the
chosen maximal torus inclusion of \(Z\) and then the quotient map to
\(\pi_1(Z)\). This indexing map commutes with the Galois action.
The component map is continuous by continuity of the section and the
group operations. Continuity of the projection and of evaluation at each
fixed index gives the required coordinatewise continuity.

The identity
\[
c(x)^{-1}c(xy)=s(w)c(y)s(w)^{-1}
\]
reduces the cocycle law to computing the projection after conjugation.
Write \(c(y)\) as a new central element times an included old dual group
element. The section acts on the first factor by the given Galois action.
The intertwining hypothesis keeps the second factor in the old group,
where the projection is trivial. Equivariance of restriction on the
lattices and of `index` now gives the cocycle law. The component of
\(s(w)\) is the identity, which also gives naturality for the specified
pinning and section.

## Restriction on maximal tori

First transport the given formula for a new central element from the
chosen maximal torus to any other one. The comparison of fundamental
groups identifies its characters in the two coordinate systems. The dual
model realizes the change of coordinates by conjugation, which fixes
the central element.

Consider the pair of compatible tori with maps \(Z\xrightarrow{k}T_1
\xrightarrow{r}T\). Factor an element of the dual of \(T_1\) as above.
The new central factor lies in this dual torus, so the included old
factor also lies there. It commutes with the image of the dual of \(T\).
Injectivity of the inclusion and the self-centralizing property of the
old dual torus put the old factor in that torus. Thus its coordinates
on the dual of \(T_1\) are a pullback along \(r\). The equality
\(k\gg r=0\) follows by composing with the torus inclusion and using
the kernel property of \(Z\). Consequently restriction to \(Z\) kills
the old factor. For the new factor, `index_factor` uses the defining
torus factorization formula for the map on fundamental groups.

Finally compare this compatible torus with an arbitrary maximal torus.
Inner conjugation preserves the factorization of the central inclusion.
On the dual side the projection on the kernel is a homomorphism to a
commutative group, so conjugation leaves its value unchanged. Transporting
the restriction formula proves the `torus` field for every choice.
