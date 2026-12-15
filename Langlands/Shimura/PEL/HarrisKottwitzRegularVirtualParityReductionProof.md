# Proof of the parity reduction for regular virtual correction

`harrisKottwitzRegularVirtualParityReduction` proves `HarrisKottwitzRegularVirtualParityReductionStatement`.

For the regular rational element, the minimal polynomial is the separable reduced characteristic polynomial. Its degree $n$ gives the degree of the commutant field over $K$ by the singleton-adjoin dimension formula. Both the commutant field over its fixed field and $K$ over $E$ have degree two, so the fixed field has degree $[E:\mathbb Q] n$ over the rationals.

Apply `VirtualDifferences.unobstructed_iff` with this degree. A correction supplies an unobstructed matching family, so in even degree this family has finite parity. Conversely, in even degree use the matching family of the hypothesis. In odd degree combine `harrisKottwitzVirtualAwayDifferences` with `harrisKottwitzVirtualAtPDifferences`. Their common input is the supplied reference, and the away comparison supplies finite support. The degree test gives unobstructedness in both cases.

Finally `VirtualDifferences.exists_localizes_of_unobstructed` handles every unobstructed family. `harrisKottwitzVirtualChangeRealization` handles every matching family and lift with the very same Dieudonné realization selected above.
