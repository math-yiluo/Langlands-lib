# Geometric points of the normalized fixed Weil group

This is the discreteness argument for Ngô, *Le lemme fondamental pour les
algèbres de Lie*, Lemma 3.8.1 and Proposition 3.8.2, pp. 48–49.

Let \(K\) be a field and \(B\) a flat \(K[[t]]\)-algebra equipped with a
group action. `Loop.LaurentUnitsDescend K B` means that for every
algebraically closed extension \(L/K\) every unit of
\(B\otimes_{K[[t]]}L((t))\) is a product of units from the base changes
to \(K((t))\) and \(L[[t]]\).

For a smooth affine group \(H\) representing the fixed Weil point functor
of this cover and a character group, `LaurentUnitsDescend.ratio_integral`
uses the following observation. An endomorphism of \(L\) over \(K\)
preserves \(L[[t]]\) and fixes \(K((t))\). Thus on each character the
ratio of the transformed loop to the original one is integral. The tensor
extension of \(L[[t]]\to L((t))\) is injective by flatness, so
`FactorsUnits.ratio_mem_range` lifts the entire ratio. Naturality of the
representing isomorphism identifies the lift with a positive loop.

The field comparison `fieldCosetComparison` now implies invariance of the
framed class. Over algebraically closed \(K\), an ind-scheme presentation
therefore gives `ConstantOnDomains` by `FixedOnClosedFields.constantOnDomains`.
For a presentation by finite type stages each stage has finitely many
geometric points. The geometric topology is discrete and the dimension is
zero by `geometricTopology_spec`, since the identity loop supplies a point.

For the application to normalization, `NormalizedCover.principal` decomposes
the étale generic algebra over the fraction field of a henselian discrete
valuation ring into finite field extensions. Each integral closure is a
discrete valuation ring. Their finite product is a principal ideal ring.
`LaurentUnitsDescend.of_normalization` uses this fact, finiteness and
freeness of the normalization, and the hypothesis `BranchExtensionStatement`
to deduce the required factorization for the normalization of any finite
free generically étale algebra over the geometric disc.
