# Scalar extension of Hopf coordinates for primitive covectors

Let \(k\to K\) be a field extension in a common universe, let \(p\) be a
natural number, and take \(T\) in `FinitePGroupScheme p k`. Write \(A_T\)
for `AffineCoordinates.hopfAlgebra T.G.toGrp`. The group \(T_K\) is the
actual pullback in `FinitePGroupScheme.baseChange`. The definition
`DieudonneCovectors.primitiveCoordinateEquiv` gives a \(K\)-bialgebra
isomorphism
\[
  e_T:K\otimes_k A_T\longrightarrow A_{T_K}.
\]
This geometric construction needs neither perfectness nor a characteristic
hypothesis. It applies to nonreduced groups and to transcendental extensions.

The algebra \(A_T\) comes from a chosen presentation of the affine group.
Write \(c_T\) for `BorelFieldExtension.coordEquiv`, the identification of
global functions with \(A_T\), and \(\pi_T:T_K\to T\) for the first projection.
For \(a\in A_T\), `primitiveCoordinateEquiv_one_tmul` gives
\[
  e_T(1\otimes a)=c_{T_K}\bigl(\pi_T^*(c_T^{-1}(a))\bigr).
\]
For every homomorphism \(f:T\to U\) and \(a\in A_U\),
`primitiveCoordinateEquiv_naturality` gives
\[
  f_K^* e_U(1\otimes a)=e_T(1\otimes f^*a),
\]
where the two Hopf pullbacks are `AffineHopfMorphism.pullback`.

## Construction and proof

The construction is derived from `AffineCoordinates.hopfSpecIso` and
`HopfCoordinates.baseChangeSpecIso`. Compose the spectrum presentation of
\(T_K\) with the base change of the inverse presentation of \(T\), then
identify the resulting pullback with the spectrum of the tensor product.
Full faithfulness of `hopfSpec` turns this group isomorphism into the desired
bialgebra equivalence in the opposite direction.

On spectra, the map induced by \(a\mapsto 1\otimes a\) is the first
projection in tensor coordinates by `FiniteSource.tensorIso_hom_includeRight`.
Naturality of that projection cancels the inverse and forward presentations
of \(T\). Passing to global functions using naturality of `Scheme.ΓSpecIso`
gives the formula for \(e_T\). Applying the same argument to
`AffineHopfMorphism.pullback_map` identifies each Hopf pullback with
pullback of global functions in these coordinates. The naturality formula
now follows by applying global sections to the square for \(f\) and \(f_K\).

## Relation to covectors

Jean-Marc Fontaine, *Groupes p-divisibles sur les corps locaux*, Astérisque
47–48 (1977), Chapter III, no. 2.2, printed pp. 134–135, uses the extended
affine algebra \(k'\otimes_k B_G\) in the primitive covector formula for a
finite extension. The comparison above supplies the coordinate identification
for finite groups over arbitrary field extensions. Passage to Witt modules
and the isomorphism of Proposition 2.2(i) are separate from this calculation.
