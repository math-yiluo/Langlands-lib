# A product with one factor

This module proves `KPOneBlockProductStatement` (module `KPProductAssociativityStatement`) as the theorem `kpOneBlockProduct`. Let \(\pi\) be an irreducible genuine representation of the Kazhdan–Patterson cover \(G_m\) of \(\mathrm{GL}_m(F)\) whose centre acts by the character \(\omega\). Let \(\tau\) be a metaplectic tensor product of the one-term family \((\pi)\) for \(\omega\) on the covered Levi of the one-block shape `oneBlock m hm`. Then the normalized induction of \(\tau\) along that shape is isomorphic to \(\pi\).

In Kaplan, Lapid and Zou, *Classification of irreducible representations of metaplectic covers of the general linear group over a non-archimedean local field* (Represent. Theory 27, 2023), this is Remark 4.9 for a character equal to the central character of \(\pi\): the metaplectic tensor product of the single representation \(\pi\) is then \(\pi\) itself. The other ingredient is that induction along a single block is induction from the whole group to itself. The Lean proof does not compute the tensor product from its construction. It shows that the Jacquet module of \(\pi\) along the one-block shape is a metaplectic tensor product of \((\pi)\) for \(\omega\), and then applies the uniqueness of metaplectic tensor products.

## Induction from the whole covered Levi

- `kpLeviInduction_identityIso σ D hn J X`: normalized induction `kpLeviInduction σ D hn` from a covered standard Levi `kpStandardLevi σ J` to itself is isomorphic to the identity. This is `Aubert.General.leviFullInductionIso` (induction along the trivial parabolic, whose radical is trivial), followed by `Aubert.General.conjugationFunctorOneIso` for conjugation by the identity element. It is the induction counterpart of `kpLeviJacquet_identityIso` (module `KPUniformJacquetDetection`).

## The one-block comparison

The remaining declarations fix \(s>0\), a cocycle \(\kappa_0\) of \(\mathrm{GL}_s(F)\), and the cover \(\sigma = \kappa_0\cdot c_{H,c}\), the cocycle `κ₀.pointwiseMul (determinantTwist H c)`, with local splitting `D`.

- `blockLeviCocycle_oneBlock_apply`: on the one-block shape, the block Levi cocycle `blockLeviCocycle (oneBlock s hs) (fun _ => κ₀) H c` is \(\sigma\) read through the Levi embedding. The product of the block cocycles has a single factor \(\kappa_0\). The torus pairing over one index has no pair \(i<j\) and reduces to \(H(\det g,\det h)^c\), which is `determinantTwist H c`. The Levi embedding is the single coordinate (`Langlands.Classification.QuotientHom.oneBlock_leviEmbedding`).
- `oneBlockTrivialMapData`: hence the comparison of `blockLeviCocycle (oneBlock s hs) (fun _ => κ₀) H c` with \(\sigma\) along the Levi embedding can be taken with comparison cochain identically \(1\).
- `oneBlockInductionJacquetIso`: for a genuine representation \(\pi\) of the cover, normalized induction along the one-block shape of the normalized Jacquet module of \(\pi\) along the same shape is isomorphic to \(\pi\). Both sides are pulled back to the whole covered standard Levi along `kpWholeLeviEquiv`. There the induction is `kpNormalizedInductionShapeIso` (for the full root set and `kpRootShape_univ_eq_oneBlockShape`), followed by `kpLeviInduction_identityIso`, and the Jacquet module is `oneBlockJacquetIso` (module `KPOneBlockMetaplecticTensor`). The pullbacks along an equivalence and its inverse cancel by `SmoothRep.pullbackSymmIso`, and the resulting isomorphism of smooth representations is one of genuine representations (`ObjectProperty.isoMk`).

## The Hilbert symbol hypotheses

Two private lemmas give the hypotheses of the uniqueness theorem for both choices of \(H\), the norm residue pairing `KTheory.hilbertNormResiduePairing hζ` and its inverse. They repeat the private lemmas with the same names in the module `KPProductIrreducibilityIndependence`.

- `hilbertSymbol_choice_skew`: \(H(b,a) = H(a,b)^{-1}\), from `KTheory.hilbertNormResidue_mul_swap`.
- `hilbertSymbol_choice_radical`: \(H(a,b) = 1\) for all \(b\) exactly when \(a\) is an \(n\)-th power. This is the nondegeneracy of the pairing on \(F^\times/F^{\times n}\), part of `KTheory.hilbertNormResidue_localLaws`.

## The theorem

`kpOneBlockProduct : KPOneBlockProductStatement` takes the data of the statement, with comparison \(\mu\) and metaplectic tensor product \(\tau\).

1. Let \(J\) be the normalized Jacquet module of \(\pi\) along `oneBlock m hm`. By `isGenuineMetaplecticTensorProduct_of_eq_oneBlockShape` (module `KPOneBlockMetaplecticTensor`), applied with the comparison `oneBlockTrivialMapData`, \(J\) is a metaplectic tensor product of \((\pi)\) for \(\omega\).
2. A metaplectic tensor product does not depend on the comparison cochain (`isGenuineMetaplecticTensorProduct_iff_of_comparison`, module `MetaplecticTensorProductComparison`), so \(J\) is also one for the comparison \(\mu\) of the statement.
3. The uniqueness theorem `nonempty_iso_of_isGenuineMetaplecticTensorProduct` (module `KPTensorUniqueness`) gives \(J\cong\tau\). Its torus hypotheses for \(G_m\) and for the block cover \(G_m\) are the diagonal law `steinbergKPCocycle_diagonal`, transported along `steinbergKPCocycle_eq_twist_zero`. The diagonal law uses the hypothesis that the Steinberg character sends the defect of each simple root to \(H^{-1}\) and the skew-symmetry of \(H^{-1}\). The skew-symmetry and radical hypotheses on \(H\) are the two lemmas above.
4. Normalized induction carries \(\tau\cong J\) to an isomorphism of inductions. `oneBlockInductionJacquetIso` identifies the induction of \(J\) with \(\pi\).
