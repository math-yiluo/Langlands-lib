# The nonarchimedean composite identity from the global inputs

The module `Langlands.Endoscopy.Tempered.CompositeFiniteReductionProof` proves
`compositeFiniteReduction : CompositeFiniteReductionStatement`. This is the
reduction in the proof of [Arthur, Lemma 6.6.3, p. 358] and
[Mok, Proposition 7.7.1], stated in `CompositeFiniteReductionStatement`. The
conclusion is `CompositeData.ProductIdentity` with no further local factor
(`m = 0`). So the full matched identity `Θ̃_φ(f) = S^{G₊}_{φ₊} ⊗ S^{G₋}_{φ₋}(f^G)`
holds at `u`.

## Auxiliary lemmas

* `RetainedInput.identity` gives `P.twisted = P.stable` from either case of
  `RetainedInput`. In the `descent` case the forms are pulled back along `T`
  from the lower pair, whose forms agree. The `small` case is the identity itself.
* `crossRelation_of_eq` shows that equal forms satisfy the `CrossRelation`
  used by the Library's extraction. It follows by commutativity of
  multiplication.

## Proof of `compositeFiniteReduction`

1. `restrictedComparison` (`Langlands.Endoscopy.Real.RestrictedComparisonProof`)
   turns `Membership`, `ArchTests`, `StableModel`, `Expansion` and
   `SmallerDegree` into the restricted global comparison `D.Comparison`.
2. `productExtraction` (`Langlands.Endoscopy.Real.ProductExtractionProof`)
   applies to the family `family L d aux fin`. Its inputs are the comparison,
   `Normalized`, `Factorization` and `Separation`, with the cross relations at
   the real places from `RealFormsAgree` through `crossRelation_of_eq`. It
   gives `LocalFormFamily.ProductIdentity`. For all tests at the distinguished
   real place, the auxiliary real places and the retained finite places, the
   product of the twisted values equals the product of the stable values.
3. `NonzeroTests` gives a test `xd` with `d.stable xd ≠ 0`, tests `ya a` and
   tests `zs s` with nonzero stable values.
4. Let `f` match a sum of tensors. `Local.exists_forms_of_matches` gives a
   test `x0` of `L.forms`. Its twisted value is `Θ̃_φ(f)`, and its stable
   value is `CompositeData.value`.
5. Specialize the product identity of step 2 to `xd`, `ya`, and the finite test
   that is `x0` at `u` and `zs s` at each `s`. `Fintype.prod_option` splits off
   the factor at `u`.
6. `RealFormsAgree` and `RetainedInput.identity` replace each twisted value away
   from `u` by its stable value. The common factor
   `d.stable xd · ∏ (aux a).stable (ya a) · ∏ (fin s).stable (zs s)` is
   nonzero by step 3. Cancelling it gives `Θ̃_φ(f) = CompositeData.value`.

The witness of `ProductIdentity` has `m = 0`, so the extra product is empty. The
hypothesis `Globalizes` is not used by the proof. It records how the global
data relate to the local data at `u`. The proof uses only the link that the
pure tests provide.

## References

* [Arthur] J. Arthur, *The endoscopic classification of representations:
  orthogonal and symplectic groups*, AMS Colloquium Publications 61, 2013,
  Lemma 6.6.3 pp. 357–358.
* [Mok] C. P. Mok, *Endoscopic classification of representations of
  quasi-split unitary groups*, arXiv:1206.0882v5 (2013), published in
  Mem. Amer. Math. Soc. 235 (2015), no. 1108; page numbers are those of
  arXiv version 5: Proposition 7.7.1 p. 214.
