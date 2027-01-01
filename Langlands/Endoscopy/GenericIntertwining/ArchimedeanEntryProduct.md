# Pinned factors in diagonal coordinates

For a complete linear flag let \(\sigma\) be a Hilbert representation
of the zero Levi. `HasEntryCharacters` says that a diagonal element
with entries \(x_k\) acts in all continuous matrix coefficients by the
scalar \(\prod_k\chi_k(x_k)\). Only the restriction of the characters
to this subgroup is used. The theorem `HasEntryCharacters.coroot`
substitutes the diagonal with \(x\) at \(i\), \(x^{-1}\) at \(j\),
and ones elsewhere, for distinct indices and \(\|x\|=1\). Splitting
the finite product gives \(\chi_i(x)\chi_j(x)^{-1}\).

Suppose the given real or complex character data \(\delta_k\) have
exponent zero and give this action, \(\sigma\) has nonzero space, and
a spectrum is detected over \(a\in\mathbb R^\times\). In each field
the corresponding `QuotientBlock` is the singleton block for
\(\delta_i\delta_j^{-1}\) at the self-dual scale. The complex additive
parameter is the image of \(a\) under the real inclusion. The theorems
`glReal_entryPinned` and `glComplex_entryPinned` identify the pinned
function of the detected blocks on each ordered pair of distinct
indices with the pinned function of this block. Indeed, the coroot
calculation gives another weight for the same phase used in
`ArchimedeanEntryWeights`. The equality follows by `Weight.unique`.

Writing \(u\) for the diagonal coordinates of any split parameter,
`realEntryProduct` and `complexEntryProduct` are the respective products
\[
  \prod_{i<j,\ p(j)<p(i)}
    \operatorname{pinned}_{\delta_i\delta_j^{-1}}(u_i-u_j).
\]
`glReal_inversionMultiplier` and `glComplex_inversionMultiplier`
identify these products with `LinearDirections.inversionMultiplier`
for any signed entry frame at the self-dual scale. Each inversion has
distinct indices, so `ArchimedeanEntryScale` gives correction one and
`entryCoordinates_axis` gives the displayed difference. These are
pointwise scalar identities, including for an empty inversion set.

This is a calculation of the normalization in AGIKMS v3 §1.7,
pp. 24–25, for the complete linear flags in the comparison of Theorem
1.8.1, p. 27. It assumes the indicated action and detection. It does
not assert the regularity of each meromorphic factor at the evaluation
point.
