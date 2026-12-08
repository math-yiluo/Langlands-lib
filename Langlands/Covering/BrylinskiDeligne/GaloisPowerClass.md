# The class in \(F^\times/F^{\times n}\) of an element of the absolute Galois group

Let `F : PadicField.{u} p` be a finite extension of \(\mathbb Q_p\), with the topology, valuation
and local-field structure of `F.canonicalTopologicalData` as local instances, and let \(n\) be a
positive integer (`[NeZero n]`). Write \(\Gamma_F\) for the absolute Galois group
`Field.absoluteGaloisGroup F.Carrier`, the automorphism group of the chosen algebraic closure
`AlgebraicClosure F.Carrier` with its Krull topology, and \(W_F\) for the local Weil group
`Weil.Local.localWeilGroup F`, with its homomorphism `Weil.Local.localProjection F` to
\(\Gamma_F\).

The module `Langlands.Covering.BrylinskiDeligne.LocalLGroup` defines
`weilPowerClass F n : localWeilGroup F →* UnitsModPow F.Carrier n`: geometrically normalized
local reciprocity \(W_F \to F^\times\) followed by the quotient map to
\(F^\times/F^{\times n}\). The module `Langlands.Covering.BrylinskiDeligne.GaloisPowerClass`
extends it to \(\Gamma_F\).

## Declarations

- `exists_fixingSubgroup_le_ker_weilPowerClass F n`: there is a finite abelian extension
  `K : FiniteAbelianExtension F.Carrier` (a finite Galois extension of \(F\) inside the
  algebraic closure with abelian Galois group) such that every \(w \in W_F\) whose image
  `localProjection F w` fixes `K` pointwise satisfies `weilPowerClass F n w = 1`.
- `galoisPowerClassExtension F n` is such an extension, chosen with `Classical.choose`, and
  `galoisPowerClassExtension_spec` is its defining property.
- `weilPowerClassRestriction F n : localWeilGroup F →* (galoisPowerClassExtension F n).galoisGroup`
  is `localProjection F` followed by restriction to that extension
  (`FiniteAbelianExtension.restriction`). `weilPowerClassRestriction_surjective` states that it
  is onto, and `ker_weilPowerClassRestriction_le` that its kernel lies in the kernel of
  `weilPowerClass F n`.
- `galoisPowerClass F n : Field.absoluteGaloisGroup F.Carrier →* UnitsModPow F.Carrier n` is
  restriction to `galoisPowerClassExtension F n` followed by the homomorphism
  \(\mathrm{Gal}(K/F) \to F^\times/F^{\times n}\) through which `weilPowerClass F n` factors
  (`MonoidHom.liftOfSurjective`).
- `galoisPowerClass_localProjection` (a `simp` lemma):
  `galoisPowerClass F n (localProjection F w) = weilPowerClass F n w` for every \(w \in W_F\).
- `fixingSubgroup_le_ker_galoisPowerClass`: the subgroup of \(\Gamma_F\) fixing
  `galoisPowerClassExtension F n` lies in the kernel of `galoisPowerClass F n`.
- `isOpen_ker_galoisPowerClass`: the kernel of `galoisPowerClass F n` is open in \(\Gamma_F\).
- `continuous_galoisPowerClass`: `galoisPowerClass F n` is continuous when
  \(F^\times/F^{\times n}\) carries the discrete topology (stated as
  `@Continuous _ _ _ ⊥ (galoisPowerClass F n)`).
- `eq_galoisPowerClass`: every homomorphism
  `φ : Field.absoluteGaloisGroup F.Carrier →* UnitsModPow F.Carrier n` that is continuous for
  the discrete topology on \(F^\times/F^{\times n}\) and satisfies
  `φ (localProjection F w) = weilPowerClass F n w` for all \(w \in W_F\) equals
  `galoisPowerClass F n`. In particular `galoisPowerClass F n` does not depend on the choice of
  `galoisPowerClassExtension F n`.

## Proofs

- `exists_fixingSubgroup_le_ker_weilPowerClass`. Since \(F\) has characteristic zero,
  \(n \neq 0\) in \(F\). The subgroup \(F^{\times n}\) (`unitsPow F.Carrier n`) is open
  (`GaloisCohomology.Local.isOpen_range_powMonoidHom`) and of finite index
  (`GaloisCohomology.Local.finite_quotient_range_powMonoidHom`). The existence theorem
  `ClassFieldTheory.Local.exists_finiteAbelian_normSubgroup_le` gives a finite abelian extension
  `K` whose norm group `normSubgroup F.Carrier K` lies in \(F^{\times n}\). For
  \(w \in W_F\), `Weil.Local.reciprocityUnits_mem_normSubgroup_iff`, applied to the reciprocity
  isomorphism `canonicalStandaloneReciprocity F` and its geometric normalization
  `canonicalStandaloneReciprocity_geometric F`, states that the reciprocity image of \(w\) is a
  norm from `K` exactly when `localProjection F w` fixes `K`. Such a \(w\) therefore has
  reciprocity image in \(F^{\times n}\), and `weilPowerClass_apply` identifies
  `weilPowerClass F n w` with the class of that image.
- `weilPowerClassRestriction_surjective`. Restriction \(\Gamma_F \to \mathrm{Gal}(K/F)\) is onto
  (`AlgEquiv.restrictNormalHom_surjective`; the algebraic closure is Galois over \(F\) because
  \(F\) is perfect). For \(g \in \mathrm{Gal}(K/F)\) the fibre of restriction over \(g\) is
  open, because restriction is continuous and \(\mathrm{Gal}(K/F)\) is discrete, and nonempty.
  The image of \(W_F\) is dense in \(\Gamma_F\) (`Weil.Local.localProjection_denseRange`), so it
  meets this fibre (`DenseRange.exists_mem_open`).
- `ker_weilPowerClassRestriction_le` is `galoisPowerClassExtension_spec`, since restriction to
  `K` is trivial exactly on the fixing subgroup of `K`
  (`FiniteAbelianExtension.restriction_eq_one_iff`).
- `galoisPowerClass_localProjection` is `MonoidHom.liftOfRightInverse_comp_apply`: the lifted
  homomorphism composed with `weilPowerClassRestriction F n` is `weilPowerClass F n`.
- `fixingSubgroup_le_ker_galoisPowerClass`: an element fixing `K` restricts to \(1\)
  (`FiniteAbelianExtension.restriction_eq_one_iff`), and the lifted homomorphism sends \(1\) to
  \(1\).
- `isOpen_ker_galoisPowerClass`: the fixing subgroup of the finite extension `K` is open
  (`IntermediateField.fixingSubgroup_isOpen`), and a subgroup containing an open subgroup is
  open (`Subgroup.isOpen_mono`).
- `continuous_galoisPowerClass`: restriction to `K` is continuous and every map out of the
  discrete group \(\mathrm{Gal}(K/F)\) is continuous.
- `eq_galoisPowerClass`: two continuous maps to a Hausdorff (here discrete) space that agree on
  the dense image of \(W_F\) are equal (`DenseRange.equalizer`).

## Relation to the literature

M. H. Weissman, *Split metaplectic groups and their L-groups*, J. reine angew. Math. 696 (2014),
89–141, registered as `weissman-2014-split-metaplectic-groups`. On p. 103, \(\Gamma_F\) is the
full Galois group of a separable closure of \(F\). In §3.1.2, p. 104, Weissman writes
\(\hat F^\times\) for the inverse limit of the finite quotients \(F^\times/U\) over the open
subgroups \(U\) of finite index, and writes the reciprocity map of local class field theory,
normalized so that a geometric Frobenius element maps to a uniformizing element, as an
isomorphism \(\mathrm{rec} : \Gamma_F \to \hat F^\times\). Since \(\hat F^\times\) is abelian
and \(\Gamma_F\) is not (for example the splitting field of \(X^3 - 5\) over \(\mathbb Q_5\) has
Galois group \(S_3\)), this map is to be read as the composite
\[
  \Gamma_F \to \Gamma_F^{\mathrm{ab}} \xrightarrow{\ \sim\ } \hat F^\times
\]
of the quotient by the closure of the commutator subgroup with the reciprocity isomorphism of the
topological abelianization; only the second arrow is an isomorphism. Under the standing
hypothesis of §3.1.1 that \(F\) contains the \(n\)-th roots of unity, Weissman defines a locally
constant function \(h\) on \(\Gamma_F \times \Gamma_F\) by
\(h(\gamma_1, \gamma_2) = \mathrm{Hilb}_n(\mathrm{rec}(\gamma_1), \mathrm{rec}(\gamma_2))\). The
Hilbert symbol depends on its arguments only through \(F^\times/F^{\times n}\), and
\(F^{\times n}\) is open of finite index, so \(h\) uses \(\mathrm{rec}\) only through its
composite with the projection \(\hat F^\times \to F^\times/F^{\times n}\). This module
constructs that composite for every positive \(n\); it does not need the root-of-unity
hypothesis.

`galoisPowerClass F n` plays the role of that composite. It is not built from
\(\mathrm{rec}\) or from \(\hat F^\times\). It is obtained by finite descent: `weilPowerClass
F n`, which uses the geometrically normalized reciprocity map `canonicalStandaloneReciprocity
F` of the Library, kills the inverse image in \(W_F\) of the fixing subgroup of a finite abelian
extension \(K\), so it descends to \(\mathrm{Gal}(K/F)\), and `galoisPowerClass F n` is the
descended map composed with restriction \(\Gamma_F \to \mathrm{Gal}(K/F)\). By
`eq_galoisPowerClass` it is the unique continuous homomorphism that agrees on \(W_F\) with
`weilPowerClass F n`.

The Library already compares Weil reciprocity with the completion. The second component of
`Langlands.LocalClassField.weilReciprocityTheorems`, the proposition
`WeilReciprocityCompletion`, gives for every geometrically normalized Weil reciprocity
isomorphism \(e : W_F^{\mathrm{ab}} \simeq F^\times\) (in particular for
`canonicalStandaloneReciprocity F`, by `canonicalStandaloneReciprocity_geometric`) a unique
topological isomorphism \(c : \hat F^\times \simeq \Gamma_F^{\mathrm{ab}}\) satisfying
`CompletionComparisonRelation`: \(c\) composed with the canonical map
\(F^\times \to \hat F^\times\) equals \(e^{-1}\) followed by the map
\(W_F^{\mathrm{ab}} \to \Gamma_F^{\mathrm{ab}}\). Taking \(c^{-1}\) as the isomorphism in
Weissman's \(\mathrm{rec}\), the composite of \(\mathrm{rec}\) with `Weil.Local.localProjection
F` is geometrically normalized Weil reciprocity \(W_F \to F^\times\) followed by the canonical
map \(F^\times \to \hat F^\times\). After the projection to \(F^\times/F^{\times n}\), Weissman's
composite is therefore a continuous homomorphism \(\Gamma_F \to F^\times/F^{\times n}\) that
agrees on \(W_F\) with `weilPowerClass F n`, and `eq_galoisPowerClass` identifies it with
`galoisPowerClass F n`. This module does not itself state that comparison.
