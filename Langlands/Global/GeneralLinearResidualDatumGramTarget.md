# Target translation exponents on the Gram contour

For a `DatumGramContour` with `HasCorootChart`, `exists_target_permutation` gives each matching Weyl representative a single permutation $\tau$ preserving the block sizes. At every contour point with source coefficients $s$, the exponent of the translated target profile in the Gram formula is
\[
  \operatorname{datumMellinExponent}(L,\operatorname{target})_j
    = -\overline{s_{\tau(j)}}.
\]
The permutation is independent of both the real and imaginary contour variables.

The calculation derives from the determinant parameter formula in `DatumGramContour.exists_permutation` and duality of the target height chart. For a vector of block heights $y$, `corootHeight` sums the relative simple coroots with coefficients $L(y)$. If $y$ is the height of $g$, this sum pairs with every relative real parameter just as the Iwasawa height of $g$ does. Indeed, write the parameter in the target chart, recover its coordinates by evaluation on the coroots, and use injectivity of the height chart to identify $L(y)$ with the Mellin coordinates. Both pairings are then the same real inner product.

For a centred complex vector of coefficients the total determinant correction in the centred block characters cancels. Thus `pairing_datumBlockParameter_centred` reduces the complex pairing to the preceding real calculation. Surjectivity of the block height map gives the formula at every $y$. The permuted source vector remains centred by `source_centred` and preservation of block sizes. Evaluation on each coordinate vector followed by negative conjugation gives the asserted target exponent.
