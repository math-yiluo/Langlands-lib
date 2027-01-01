# Compact character of a pair of diagonal entries

For complete real and complex linear flags, the scalar calculation in
AGIKMS, arXiv:2410.13504v3, §1.7 and §§2.1–2.3 involves a character
for each inverted pair. This module reads the compact part directly
from the action on the zero Levi.

For \(i\ne j\) and \(|x|=1\), `FlagPair.entryUnit` is the diagonal
matrix with \(x\) in slot \(i\), \(x^{-1}\) in slot \(j\), and ones
elsewhere. The zero Levi membership follows from the entrywise norm
criterion. Given a detected spectrum on a nonzero representation,
`glReal_entryWeight` and `glComplex_entryWeight` produce a character
\(\delta\) of exponent zero such that every continuous linear form
\(\ell\) satisfies
\[
    \ell(\sigma(\mathrm{entryUnit}_{ij}(x))v)=\delta(x)\ell(v).
\]
The pinned function of the detected block equals the pinned function
of the single character block `realEntryBlock` or `complexEntryBlock`
for this \(\delta\). The real measure scale is \(\sqrt{|a|}\) and the
complex scale is its square, with additive parameter the image of \(a\).

The proof uses `entry_images` to compare both unipotent images of the
matrix chart with those of the detected chart. `Detected.read_weight`
uses rigidity of the compact diagonal maps for these images and the
fixed ground parameter and self-dual scales. In the case of circle
reversal the observed character is inverted. The dual block then
has the same pinned function by `Weight.pinned_dual`. The result
identifies the function for every complex argument and leaves the
split argument and the entry volume correction separate.
