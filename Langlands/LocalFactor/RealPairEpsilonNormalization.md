# Normalization of the real pair epsilon factor

This module proves for the real pair epsilon factor `realPairEpsilon` what
`Langlands.LocalFactor.RealPairLFactorNormalization` proves for the real pair
L-factor: the factor is symmetric in its two presentations, and it does not
change when either presentation is replaced by its normalization
`realBlockNormalize`. In that normalization an induced block of weight zero and
exponent `t` splits into the two real characters with exponent `t` and parities
`1` and `0`, and an induced block of negative weight becomes the block of the
opposite weight (`ComplexCharacterData.conj`).

The epsilon factors are those of the Library's
`Langlands.LocalFactor.ArchimedeanScaling`, attached to the additive character
`x ↦ exp(2πi a x)` and to `c` times Lebesgue measure. All lemmas hold for every
real unit `a`, every positive scale `c` and every `s : ℂ`.

## Closed forms

Write `sg a = a/|a|` and `ab a = |a|`, both as complex numbers (`sg`, `ab`).
The Library constructors evaluate the epsilon factor of a single real block as
follows (`coe_epsilon_character`, `coe_epsilon_induced`):

| Block | Epsilon factor |
| --- | --- |
| character of parity `p` and exponent `u` | `charEps a c s p u = c · sg(a)^p · |a|^u · |a|^(s-1) · i^p` |
| induced, weight `w` and exponent `u` | `indEps a c s w u = c² · sg(a) · sg(a)^w · |a|^(2u) · |a|^(2(s-1)) · i^(|w|+1)` |

The second line is `ComplexCharacterData.realInducedEpsilon`, the epsilon factor
of the two-dimensional induced representation with its extra phase `i`. The
closed form uses that the complex character of weight `w` and exponent `u`
sends the real unit `a` to `sg(a)^w · |a|^(2u)`. Since `sg(a)² = 1`, the value
`indEps a c s w u` depends only on `|w|` (`indEps_neg`).

## Block identities

`pairBlockEpsilon a c hc s x y` is the epsilon factor, as a complex number, of
the Library's tensor product `RealBlock.tensor x y`, and
`coe_realPairEpsilon` writes `realPairEpsilon xs ys` as the double product of
these block factors over the two lists. The four lemmas
`pairBlockEpsilon_char_char`, `pairBlockEpsilon_char_ind`,
`pairBlockEpsilon_ind_char` and `pairBlockEpsilon_ind_ind` evaluate the block
factor from the four cases of `RealBlock.tensor`. Two characters multiply; a
character twists an induced block; and two induced blocks of weights `w` and `w'`
give the two induced blocks of weights `w + w'` and `w - w'`.

`pairBlockEpsilon_comm` is symmetry of the block factor. In the case of two
induced blocks it uses that `indEps` is even in the weight, which exchanges
`w - w'` and `w' - w`.

`charEps_mul_charEps_parity` is the key computation: the two characters of
parities `1 + p` and `p` with a common exponent `u` have product
`indEps a c s 0 u`. In `Fin 2` the parities `1 + p` and `p` are `0` and `1`
in some order, so the sign and phase factors multiply to `sg(a)` and `i`. The
powers of `|a|` and of `c` add up to those of the induced
block. The lemma `prod_pairBlockEpsilon_normalize` follows. The product of the
block factors over the normalization of `x` against a fixed block `y` is the
block factor of `x` and `y`. For a weight-zero block against a character this is
`charEps_mul_charEps_parity`. For a weight-zero block against an induced block
of weight `w`, both expanded characters give `indEps a c s w _`, and so does
each of the two blocks of weights `w` and `-w` of the original product, using
`indEps_neg`. For a negative weight the two weights in the product against an
induced block are exchanged up to sign, which `indEps_neg` absorbs.

## Results

- `realPairEpsilon_comm`: `realPairEpsilon xs ys = realPairEpsilon ys xs`. The
  proof interchanges the two products (`prod_prod_comm`) and applies
  `pairBlockEpsilon_comm`.
- `realPairEpsilon_normalize_left` and `realPairEpsilon_normalize_right`:
  replacing `xs`, respectively `ys`, by `xs.flatMap realBlockNormalize` does not
  change the pair epsilon factor. The left lemma splits the outer product along
  the flattened list and applies `prod_pairBlockEpsilon_normalize` to each
  block. The right lemma follows by symmetry.
- `realPairEpsilon_eq_of_normalize_perm`: if the normalized lists of `xs` and
  `xs'` agree up to permutation, and so do those of `ys` and `ys'`, then
  `realPairEpsilon xs ys = realPairEpsilon xs' ys'`. The proof combines the two
  normalization lemmas with the Library's `realPairEpsilon_perm`.

These are derived comparisons of the Library's explicit block formulas. In the
theory of archimedean local factors they express that the Rankin–Selberg
epsilon factor of a pair depends only on the Langlands parameters. A
weight-zero induced block and the sum of its two parity characters have the
same semisimple parameter. The block factor formulas follow Knapp's
*Local Langlands Correspondence: The Archimedean Case*
(`knapp-1994-archimedean-llc`), §3.
