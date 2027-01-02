# Restriction of integral characters to Weil inertia

This is the local arithmetic calculation behind the test of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VII.6.5, p. 847. The reciprocity convention here is geometric.

Let \(w\mid v\) be finite places in a number field extension \(E/F\),
with ramification index one. `UnitNorm.inertiaEquiv` identifies the
actual inertia group of \(E_w\) with that of \(F_v\). Indeed the Weil
embedding is injective and its image contains all elements of degree
zero by the residue-degree criterion. Its inverse image of inertia
is inertia. Applying geometric reciprocity over \(E_w\) after the
inverse identification gives `UnitNorm.reciprocity`
\[
 I_{F_v}\longrightarrow\mathcal O_{E_w}^{\times}.
\]
Surjectivity follows from the inertia image theorem for local Weil
reciprocity and the agreement of the normalized valuation with the
completion valuation.

For a Galois extension \(E/F\) and a free integral lattice \(D\) with
action of \(G=\operatorname{Gal}(E_w/F_v)\), put
\(J=(\mathcal O_{E_w}^{\times}\otimes D)^G\).
With any commutative target \(B\), `UnitNorm.restriction` sends
\(\chi:J\to B\) to the homomorphism from inertia to
\(\operatorname{Hom}(D,B)\) given by
\[
 (i,m)\longmapsto \chi\bigl(N(\operatorname{rec}(i)\otimes m)\bigr).
\]
The map on characters is injective by surjectivity of reciprocity
on units and `UnitNorm.character_iff`.

`UnitNorm.detects` applies this result to a quotient \(J\to H\) and
an embedding \(Z\to\operatorname{Hom}(D,B)\). Given a character of
\(H\) and a homomorphism \(I_{F_v}\to Z\) whose evaluations agree by
the displayed formula, one is trivial exactly when the other is.
The evaluation identity, the quotient map and the embedding are inputs
to this last comparison.
