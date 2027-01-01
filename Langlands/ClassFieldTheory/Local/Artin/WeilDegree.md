# Residue action and Weil degree of an Artin lift

`ArtinLiftWeilDegreeStatement` is a normalization lemma for the actual
Weil projection of a nonarchimedean local field \(K\). It applies in
either characteristic and to any specified separable closure \(\Omega\).
The `IsSepClosed` instance used in the projection is included explicitly
as in `Weil.Local.SepClosedTopology`. It follows from `IsSepClosure`.

Write \(q=\#\kappa_K\) and let \(v\) be `normalizedUnitOrder`, with
\(v(\pi)=1\) on a uniformizer. For \(a\in K^\times\), every arithmetic
Artin lift \(\sigma\) of \(a\) acts on the algebraic closure of the
residue field by \((x\mapsto x^q)^{v(a)}\). There is a unique Weil
element over this particular \(\sigma\), of geometric degree \(-v(a)\).
In particular there exists a Weil element projecting to an arithmetic
lift of \(a^{-1}\), of geometric degree \(v(a)\).

This is a derived input for the nonarchimedean case of Kaletha,
*On L-embeddings and double covers of tori over local fields*, §2 p. 1235
and the torus correspondence of §3.4 pp. 1243–1246. These passages use
the Weil projection and transport multiplicative characters to stabilizers.
They leave the choice of Frobenius convention implicit. Here the Library’s
`TorusLLC.IsGeometricReciprocity` and
`Galois.FiniteField.profiniteEquivalence_geometric` fix the convention
that a uniformizer corresponds to inverse arithmetic Frobenius.

The degree assertion combines the
finite unramified normalization in `Artin.FiniteArtinNormalization`
with the finite Galois exhaustion in `LocalGalois.Separable.separableUnramified`
and the pullback defining `Weil.Local.SepClosed.localWeilGroup`.
It concerns projections and degrees and makes no uniqueness claim for
an Artin lift given only its multiplicative argument.
