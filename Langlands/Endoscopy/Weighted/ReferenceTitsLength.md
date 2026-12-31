# Lengths of the absolute Tits sections

The calculation of the integral reference for the absolute factor of Mœglin–Waldspurger I.6.3 (13) uses two geometric and two dual normalizer words. `ReferenceTitsLength` derives the inversion counts used in `DiagramReferenceGenerators` for words read from pinned Tits sections. The argument is an application of the Library's root-base Coxeter system and canonical section results.

For a word `u`, `AbsoluteWord.Chamber` identifies its absolute indices with the indices of a root pairing with base \(b\), preserving positivity. For each acting element \(k\) the permutation under this identification is \(w_k\sigma_k\), with \(w_k\) in the Weyl group and \(\sigma_k\) preserving positivity in both directions. The sign convention of `RootOrientation` tests the preimage of a positive root. `Chamber.back` removes \(\sigma_k^{-1}\) from this test. Thus the index identification gives a bijection from the negative signs to the inversion set of \(w_k^{-1}\). For a finite reduced root pairing, inversion count is Coxeter length and is unchanged by inversion. This proves `Chamber.count`.

`TitsData` specifies such a chamber and simple lifts evaluating the given word on every shortest expression of its Weyl part. `TitsData.length` chooses a shortest expression, transports its letters back to the absolute indices and extends the letter function by one away from the simple indices. The count above proves `AbsoluteWord.InversionLength`.

* `TitsData.geometric` uses the normalizer points of a split pinning and `IsCanonicalTitsSection`. `canonical` fixes the section given by `canonicalTitsProduct`.
* `TitsData.dual` uses `DualTits.SimpleLifts` and `DualTits.tits_eq`. A homomorphism on a subgroup containing the simple lifts suffices. Equality of its elements is checked in the matrix group before mapping the product.

Both constructions take the identification of the supplied word with the corresponding image of the section as input. `ArithmeticPinning.Lengths.ofTits` applies the length theorem to the outer and inner sections on both sides. `SingleModel.ofTits` combines this with the normalized period, pinned rank one actions and integral covering model. The resulting single model has the scalar-one theorem of `ReferenceSinglePinning`.
