# From selection to supported equality

`Langlands.Endoscopy.Tempered.selectedSupport` uses the full Whittaker equation and the finite selection through `selectedAction`. This gives `FixesGeneric` for precisely the splitting in `SelectedTest`.

Apply `outerExpansion` once at the source, averaging by `P.c`, and twice on the target, averaging first by the automorphism `X.first.c` of the left factor and then by `X.second.c` of the right factor. The private lemma `rightCompatibility` shows that compatibility with the right factor automorphism persists through the first average: the averaged chart is pulled back along an automorphism of the other factor, and the two factor automorphisms of the product commute, while the Fourier transform and the regular distributions are unchanged by averaging. The original transferred tests therefore give projected matching tests with the same Fourier factor, field character, forms and transfer data.

Apply `connectedRemoval` to the selected normalized induction and these averaged expansions. The Levi and target genericity hypotheses remain separate. The result gives \(z=1\), equality on the projected matches and a nonzero source test of operator value one. Substituting this value of \(z\) into the ambient part of `SelectedWeak` gives the supported equality at the original index.
