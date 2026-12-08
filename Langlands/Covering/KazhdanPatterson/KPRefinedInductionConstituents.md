# Irreducible constituents of a normalized induction through a relative induction

This module supplies lemmas for `KPProductConstituentFactorsStatement`, the constituent
factorization of regrouped products of genuine representations of the Kazhdan–Patterson type
covers. That statement is a consequence of Proposition 5.2(1) (multiexactness and
multiadditivity of the product with fixed central character) together with the regrouping
isomorphisms (5.3) of Proposition 5.2(4) in Kaplan, Lapid and Zou, *Classification of
irreducible representations of metaplectic covers of the general linear group over a
non-archimedean local field* (Represent. Theory 27, 2023). The module moves an irreducible subrepresentation or quotient of a normalized induction
from a small covered Levi to the normalized induction of an irreducible subquotient of a
relative induction, by induction in stages, Frobenius reciprocity and exactness of induction.

## Setting

Let \(F\) be a non-archimedean local field, \(n\ne0\) in \(F\) (`hn`), and \(\sigma=G_r\) the
cover of \(\mathrm{GL}_r(F)\) given by the cocycle `K r` multiplied by `determinantTwist H c`,
with local splitting data `D r`. Fix a faithful character \(\varepsilon\) of \(\mu_n(F)\);
genuine means that \(\mu_n(F)\) acts through \(\varepsilon\). Let \(B\) be a block shape of
\(r\), \(S\) a refinement of its blocks, and \(\tau\) a genuine representation of the covered
Levi of \(B\flat S\) = `B.flatten S` on which the centre of \(\sigma\) acts through a character
\(\omega\). Write \(R\) for the relative normalized induction of \(\tau\) to the covered Levi of
\(B\) (`refinedCoveredInductionFunctor B S σ (D r) hn`), and \(I(\cdot)\) for normalized
induction `kpNormalizedInduction` to \(\sigma\) of a genuine representation of a covered Levi.

## Results

- `refinedCoveredInduction_apply_center`. If the centre of \(\sigma\) acts on a smooth
  representation \(A\) of the covered Levi of \(B\flat S\) through \(\omega\), it acts on the
  relative induction of \(A\) through \(\omega\). *Proof.* A central element \(z\) lies in the
  ambient centre of the covered Levi of \(B\), which acts on the relative induction through
  `coveredLeviCenterCharacter B σ ω`
  (`refinedCoveredInduction_apply_of_mem_coveredLeviAmbientCenter`); that character takes the
  value \(\omega(z)\) at \(z\) (`coe_coveredLeviAmbientCenterEquiv`).
- `genuineSmoothProperty_refinedCoveredInduction`. If moreover \(\tau\) is nonzero, then \(R\)
  is genuine. *Proof.* For \(a\in\mu_n(F)\) the image of \(a\) is central in \(\sigma\); it acts
  on a nonzero vector of \(\tau\) both by \(\omega\) and by \(\varepsilon(a)\), so the two
  scalars agree, and the previous result gives the action on \(R\).
- `nonempty_kpNormalizedInduction_refinedCoveredInduction_iso`. For a genuine representation
  \(R\) of the covered Levi of \(B\) whose underlying representation is the relative induction
  of \(\tau\), \(I(R)\cong I(\tau)\). *Proof.* `exists_refinedInductionStages_map` applied to
  the identity of \(R\) gives an intertwiner \(I(R)\to I(\tau)\) that is injective and
  surjective, hence an isomorphism.
- `exists_irreducible_subquotient_refinedCoveredInduction_of_isSubrepresentation`. Let
  \(\tau\) be irreducible and \(Z\) an irreducible genuine representation of \(\sigma\) with an
  injective intertwiner \(Z\to I(\tau)\). Then there is an irreducible genuine representation
  \(Y\) of the covered Levi of \(B\) that is an actual subquotient of \(R\), with an injective
  intertwiner \(Z\to I(Y)\).
  *Proof.* Package \(R\) as a genuine representation by the previous results, and compose the
  embedding with \(I(\tau)\cong I(R)\). Frobenius reciprocity (`kpNormalizedFrobenius`) turns
  the nonzero map \(Z\to I(R)\) into a nonzero map \(q\) from the normalized Jacquet module of
  \(Z\) to \(R\). The Jacquet module of the irreducible \(Z\) has finite length
  (`kpNormalizedJacquet_hasFiniteLength_of_isIrreducible`), so the image of \(q\) has an
  irreducible quotient \(Y\) that is an actual subquotient of \(R\)
  (`SmoothRep.exists_irreducible_quotient_subquotient_of_nonzero`). \(Y\) is genuine as a
  subquotient of a genuine representation (`GenuineSmoothRep.property_of_subquotient`), and the
  nonzero map from the Jacquet module of \(Z\) onto \(Y\) gives the embedding \(Z\to I(Y)\)
  (`isSubrepresentation_kpNormalizedInduction_of_jacquet_hom`).
- `exists_irreducible_subquotient_refinedCoveredInduction_of_isQuotient`. The same with
  surjective intertwiners \(I(\tau)\to Z\) and \(I(Y)\to Z\).
  *Proof.* Choose the root subset \(J_0\) of the standard Levi of \(B\); it contains that of
  \(B\flat S\) (`leviRootSubsetEquiv_flatten_subset`). Read everything on covered standard
  Levis: \(I(R)\) is the standard-Levi induction `kpLeviInduction` from \(J_0\) of the pullback
  \(A\) of \(R\) (`kpNormalizedInductionShapeIso`), and \(A\) is the standard-Levi induction of
  the pullback of \(\tau\) (`refinedCoveredInductionKPLeviIso`). Hence \(A\) has finite length
  (`kpLeviInduction_hasFiniteLength_of_isIrreducible`, `smoothPullback_isIrreducible_iff`).
  Standard-Levi induction preserves short exact sequences
  (`kpLeviInduction_mapsShortExactIntertwiners`, using `kpLeviParabolicGeometry`), so the
  nonzero map from the induction of \(A\) onto the pullback of \(Z\) comes from an irreducible
  actual subquotient \(E\) of \(A\) with a nonzero map from its induction to the pullback of
  \(Z\) (`ObjectRepFiltration.exists_irreducible_subquotient_of_map_ne_zero`). \(E\) is an
  actual subquotient of \(R\) and genuine; call it \(Y\). The nonzero map is surjective because
  the pullback of \(Z\) is irreducible, and `unpullbackHom` reads it as a surjection
  \(I(Y)\to Z\).
