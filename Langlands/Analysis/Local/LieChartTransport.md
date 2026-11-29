# Transport of the Lie Weyl formula, the Weyl index and the weight

The module `Langlands.Analysis.Local.LieChartTransport` prepares Weyl's integration formula of
`Langlands.Analysis.Local.LieChartWeyl` for use with a subgroup and a subalgebra that are only
equal, not identical, to the torus `torusGroup γ` and the centralizer subalgebra
`centralizerAlg F γ`, proves that the Weyl index is finite, and identifies the weight with a
modulus of the determinant of the transverse commutator. The setting is that of
`LieChartWeyl`.

## Transport

- `conjOrbitMap hHC hcomm`: for a subgroup `H` of units contained in a commutative subalgebra
  `C`, the map `LeftQuotient H × C → R`, `(H g, y) ↦ g⁻¹ y g`; `conjOrbitMap_mk` and
  `continuous_conjOrbitMap`.
- `lintegral_conjOrbitMap_of_eq`: if `H = torusGroup γ` and `C = centralizerAlg F γ` with `γ`
  in regular position, then `lintegral_lieOrbitMap` holds for `conjOrbitMap`: there is
  `0 < K < ∞` with
  `∫⁻ p, transverseWeight F γ p.2 * f (conjOrbitMap p) ∂(ν.prod μC) = index * K * ∫⁻ x in conjOrbitMap '' {p | p.2 transversally regular}, f x ∂μR`.
  The proof substitutes the two equalities; the two orbit maps then agree definitionally.

## The Weyl index

- `unitConjAlgHom g`: conjugation `x ↦ g⁻¹ x g` as an `F`-algebra endomorphism.
- `finiteIndex_torusGroup_cartanNormalizer`: if `centralizerAlg F γ` is commutative and reduced,
  the torus has finite index in `cartanNormalizer F γ`. The cosets `n T` embed into the
  centralizer by `n ↦ n γ n⁻¹`: two of these values agree exactly when `n⁻¹ m` commutes with `γ`,
  that is lies in `T`. Every value is a root of the minimal polynomial of `γ`, and such roots
  in a reduced commutative finite-dimensional algebra are finitely many
  (`finite_setOf_aeval_eq_zero` in `Langlands.HarmonicAnalysis.UnitConjugation.RegularCentralizerEta`).

## The weight

- `isTransverselyRegular_iff_det_ne_zero`: transversal regularity means
  `det (transverseAd y) ≠ 0`.
- `transverseWeight_eq_of_scaling`: let `m : F → [0, ∞]` satisfy `m 0 = 0` and
  `addHaar.map L = (m (det L))⁻¹ • addHaar` for every linear automorphism `L` of the transverse
  space. Then `transverseWeight F γ y = m (det (transverseAd y))` for every `y` of the
  centralizer: on the regular set by comparing the two scalings on the unit ball, and off it
  because both sides vanish.
- `det_transverseAd_eq_adjointEta`: if the centralizer is commutative and has the dimension of
  the rank, then `det (transverseAd y) = η(y)`. The transverse commutator is `−ad y` on the image
  of the adjoint defect, which is an `ad y`-stable complement of the centralizer, so this is
  `adjointEta_eq_det_neg_restrict`.

## Origin

Over a nonarchimedean local field the modulus `m` is the normalized absolute value (a standard
fact that this module does not prove: a linear automorphism `L` scales additive Haar measure by
`|det L|`), so the weight is `|η|`, the weight of Weyl's integration formula on the Lie algebra
(Harish-Chandra, *Admissible invariant distributions on reductive p-adic groups*, with notes by
S. DeBacker and P. J. Sally, Jr., University Lecture Series 16, AMS, 1999, §1.3, Lemma 1.8,
printed p. 8, PDF p. 23). The
finiteness of the index is the finiteness of the Weyl group `N(C)/T` of the Cartan subalgebra.
The proofs are internal derivations.
