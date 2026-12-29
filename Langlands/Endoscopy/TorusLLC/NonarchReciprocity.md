# Geometric reciprocity on nonarchimedean Weil subgroups

`Langlands.Endoscopy.TorusLLC.nonarchReciprocity` proves
`NonarchReciprocityStatement`. Let \(F\) be a characteristic-zero
nonarchimedean local field and let \(E/F\) be any finite subextension of
\(\overline F/F\). Write \(W_E\) for the inverse image of the subgroup fixing
\(E\) under `nonarchProjection F`. There is a unique family of homomorphisms
\(r_E : W_E \to E^\times\) such that for every finite abelian \(L/E\) in
\(\overline F\), the geometric Artin symbol of \(r_E(w)\) on \(L\) is the
restriction of the projection of \(w\). Each map is continuous for the module
topology on \(E\), is surjective and has kernel \(\overline{[W_E,W_E]}\).

The proof derives this formulation from the Library's local class field
theory. The [reciprocity conventions](Reciprocity.md) specify the direction of
the maps and the sign of Frobenius.

## Separation by finite symbols

`NonarchReciprocity.eq_of_symbols` works over a characteristic-zero
nonarchimedean local field \(K\) in any algebraically closed overfield
\(\Omega\). Suppose \(a,b\in K^\times\) have the same symbols on all finite
abelian subextensions. If \(a/b\ne 1\), `normSubgroupsSeparatePoints` applied
to `CharZeroLocalField.padicField K` gives a finite abelian extension
\(D/K\) in \(\overline K\) whose norm subgroup excludes \(a/b\). Embed \(D\)
in \(\Omega\) and let \(L\) be its image. The symbol of \(a/b\) on \(L\) is
trivial. By `restrictNormalHom_geometricFiniteArtin` for the tower
\(K\to D\to L\), its symbol on \(D\) is trivial too. This contradicts
`geometricFiniteArtin_ker`.

`IsGeometricReciprocity.unique` applies this argument with \(K=E\),
\(\Omega=\overline F\) and the two values at each \(w\). Both symbols equal
the same restriction. Uniqueness thus uses no continuity hypothesis on the
family.

## The map on the common closure

First take a bundled \(p\)-adic field with its canonical topological data.
`padicReciprocity` evaluates `CommonClosure.constructedReciprocityFamily`
on the class of \(w\) in the topological abelianization of \(W_E\), as
recorded by `padicReciprocity_apply`. In the canonical structures the
pullback projection and fixing subgroup used in this construction agree by
definition with `nonarchProjection` and `weilSubgroup`.

`NonarchReciprocity.standalone` first computes the restriction of a Weil
element over a single field \(K\) on a finite abelian extension embedded in
\(\overline K\). For `canonicalStandaloneReciprocity`, the theorem
`FiniteQuotientTransport.closureFiniteRestriction_reciprocityUnits`
identifies the class of the restriction in the finite Galois abelianization
with the abelianized arithmetic symbol of the inverse unit. Since the
Galois group is abelian, `abelianizedArtinSymbol_eq_of_comm` and the lift of
the identity remove the abelianization. The arithmetic symbol of the inverse
unit is the geometric symbol. `geometricSymbol_eq_geometricFiniteArtin`
identifies it with the map used in the statement for any supplied topological
data on \(K\).

Now give \(E\) the spectral structures in `IsGeometricReciprocityAt`. The
normed algebra structure makes \(F\to E\) continuous, so
`LocalField.suppliedPadicExtension` packages these structures as topological
data over \(\mathbb Q_p\). Write \(\theta : \overline E\simeq_E\overline F\)
for `intermediateClosureEquiv`. Apply the single-field calculation to the
inverse image of \(w\) under `intermediateWeilEquiv` and the embedding of
\(L\) in \(\overline E\) obtained by composing inclusion with \(\theta^{-1}\).
The standalone reciprocity value there is \(r_E(w)\) by the construction of
the common-closure family. Conjugating the action by \(\theta\) gives the
projection of \(w\) by `intermediateGaloisMap_apply` and
`intermediateWeilEquiv_symm_projection`. This proves
`isGeometricReciprocity_padic` without requiring normality over \(F\).

## Topology and passage to the given field

`isWeilReciprocity_padic` uses the continuity and surjectivity of the
common-closure maps. `PadicField.padicTowerModuleTopology` identifies the
canonical topology on \(E\) with its module topology over \(F\). Since the
map from the topological abelianization is injective, the kernel consists
of the elements with trivial quotient class, exactly the closure of the
commutator subgroup.

Finally, `TopologicalData.eq_of_same_padicField` transfers both properties
to any supplied realization of the base field. Taking the realization
`CharZeroLocalField.topologicalData F` recovers the original topology and
valuation. Uniqueness transfers the abelianization properties to every
geometrically normalized family.
