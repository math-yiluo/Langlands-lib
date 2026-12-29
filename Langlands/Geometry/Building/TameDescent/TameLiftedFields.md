# Coefficient fields for tame descent

`Langlands.Geometry.Building.TameLiftedFieldsStatement` concerns a finite Galois
extension $l/F$ of nonarchimedean local fields with compatible valuations and
ramification index $e$ prime to the residue characteristic. Write $K$ and $L$
for the inertia fixed fields in the respective separable closures and $A$ and
$S$ for their integer rings.

The statement gives compatible scalar structures for $F\to l\to L$ and
$F\to K\to L$, and for $A\to S\to L$ and $A\to K\to L$. With these choices
$L/K$ is finite cyclic Galois of degree $e$, and $S$ is finite projective over
$A$. For each $a\in K^\times$ the order of its image in $L$ equals $e$
times its order in $K$. The two orders are normalized separately over $l$
and $F$. Thus a depth on the $F$ side is multiplied by $e$ on the $l$ side.

## Mathematical origin

This is a derived form of the field comparison in Kaletha and Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), §12.9, proof of Theorem 12.9.2,
pp. 464–465, used for the descent of filtrations in Proposition 12.9.4
(`kaletha-prasad-2023-bruhat-tits-new-approach`, PDF pp. 495–496).
In the book's notation $k=F$ and $k'$ is the maximal unramified subextension
of $l/k$. The identification $L=K\otimes_{k'}l$ leaves the totally ramified
part of degree $e$, with Galois group $\operatorname{Gal}(l/k')$. The Lean
form uses an existential choice of embeddings because the two separable
closures are fixed independently. It records cyclicity for the tame extension,
the order comparison and the module properties of the integer rings explicitly
for use with the maximal unramified building and its integral models. It does
not require $l/F$ to be totally ramified.
