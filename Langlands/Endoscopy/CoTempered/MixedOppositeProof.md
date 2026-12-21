# Proof of the opposite-type branch of Lemma 7.6.2

`Langlands.Endoscopy.CoTempered.mixedOpposite` proves `MixedOppositeStatement`.

* **Character values.** `StarMember.value` at `none` is the value of the character `PairedPacket.pairing` at `0`, and this value is `1` (`AddChar.map_zero_eq_one`).
* **Cross ratio.** `string_swap` and `segment_singles` identify the strings in the numerator of `MixedGamma.Expansion.cross` with the singles of the $d-1$ segments of length two in `MixedGamma.segments`. Near zero, `Expansion.segment` and `Expansion.regular` then turn the cross ratio into $\prod_{j<d-1}\mathrm{raw}(2j+2-d,2)$.
* **Value at zero.** `raw_segments` shows that this product is analytic at zero with value $1$.
  * Every term is analytic at zero (`term_analytic`). The denominator vanishes only when $z=1$ and the doubled weight is $-1$ (`den_ne`), and the parity hypothesis makes the weight even when $1\in Z$.
  * `Finset.prod_involution` is applied to $(j,i)\mapsto(d-2-j,\,n-1-i)$ on the index set. This involution negates the doubled weight (`weight`).
  * After reindexing $Z$ by inversion, `pair_one` shows that each pair of terms multiplies to $1$.
  * At a fixed index the weight is $0$. There `zero_weight` writes each term as $(r-z^{-1})/(r-z)$ with $r=q^{1/2}$, so the product over $Z=Z^{-1}$ is $1$.
* **Final step.** `jacquetSign` is $1$ under the parity hypothesis. So `JacquetZetaStatement` gives `jacquetProduct` the value $1$ at zero. `MixedGammaStatement` writes the ratio of (⋆) for $X$ as `jacquetProduct` times the ratio for $D'$ times the cross ratio. Products of functions extending to zero extend with the product of the values (`mul_ext`).
