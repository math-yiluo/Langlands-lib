# Spectra of products of supported source tests

Arthur, *A stable trace formula III. Proof of the main theorems*, §5,
uses the two descriptions of a local form in Lemma 5.1 to remove the
vanishing restrictions on products in Corollary 5.2 (pp. 71–73). This
module derives the spectral hypotheses for `MinimalProducts` for a system
of local `SourceFactor`s and a product map into a discrete level. It is a
conditional reduction for the minimal Levi case.

* `SourceFactor.Densities` on a label consists of a `SourceLaurentFamily`
  and Fourier densities for the orbital forms. For every free height one
  can use a common inner regular Haar measure on the corresponding unitary
  torus. In each central class in that fibre one needs the densities at
  one central point for all basis indices. The Laurent hypotheses can be
  obtained from `SourceTori.family` on a parabolic label given the rank,
  affine action and twist commutation conditions. `Densities.expansion`
  applies `SourceLaurentFamily.orbitalSpectrum` at each height.
* `FactorDescent` asks that on each height part of one label a variation
  agree with the restriction of a family on all compact tests satisfying
  `SourceDescent`. This includes the character expansions, finiteness,
  lower vanishing and transfer lifts for the recursive comparison. The
  choice can depend on the height and on the other factors.
* `ProductDescent` requires these data at every allowed parabolic label of
  each finite factor. The densities are common to the variations. For each
  variation the global test is extended from the level before comparison.

`sampledComponent_of_factor` uses `sourcePartEquiv` to discard the redundant
support condition on an allowed part. Its linear map is surjective and
carries the double-zero test condition back by definition. This gives
`sampledComponent_of_source` with the same transform for all variations.
In `ProductDescent.samples`, the remaining factor at `none` is exempt,
and every parabolic subspace at `some v` is such a part. Applying
`ComponentSamples.spectra` gives the required local spectra for the
difference form and for each applicable stable form. The proof works for
any system of global rows satisfying `MinimalProducts.Supports`. It does
not establish those factorizations or the local density and descent inputs
for specific groups.
