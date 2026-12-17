# The regular Harris CM point count

`harrisKottwitzRegularPointCount` proves
`HarrisKottwitzRegularPointCountStatement`. The totally complex field $K$
is quadratic over the totally real field $E$, so `IsCMField.ofCMExtension`
gives its CM structure. The proof then applies `regularCount_of_reverse`
to `markedFrameReverse`. The conclusion includes finite support of the
regular triple terms and the identity for the weighted trace sum.

## From points to the orbital sum

For a fixed Hecke label with nonzero combined coefficient, regularity holds
on its whole double coset. `markedFrameReverse` constructs a marking of
every point of a given isogeny class using its integral tuple frame. In the
opposite direction `markedFrameRealization` realizes each admissible pair
of conjugators. `MarkedFrame.isogenyClassEquiv` uses the two existence
results and the criterion for equality of marked points to identify the
class with the supported level orbits.

In `regularFibreClassification_of_reverse`, `fixedPoint_finiteParity` and
`regularFibreEquiv_of_parity` combine these parametrizations over the
isogeny classes. For each regular index the fibre is parametrized by an
ambient Hasse class, a relative Hasse class for the rational centralizer,
and a supported level orbit. The ambient Hasse kernel contributes its
cardinality outside the triple sum. The relative cardinality occurs in
`RegularTripleOrbitalData.term` and depends on the rational entry.

`regularCount_of_classification` uses finiteness of the geometric fixed
points for each label. The trivial Hasse classes embed the orbit set into
the corresponding fibre, so only indices in the finite image of the fixed
points can contribute for that label. The reduction
`regularCount_of_fibreEquiv` combines the weights of repeated double cosets
and removes cancellations before using regularity. The finite union of the
remaining supports suffices to exchange the label and triple sums.

## Coefficients and measures

The model Frobenius power is $j$. The local test uses the conjugated
embedding and the exponent `jReflex` from the reflex place. The source
level for $g$ uses the transporter $\operatorname{op}(g^{-1})$. Each
`traitFixedPointSum` is divided by the corresponding `transportScalar`
and weighted in the coefficient completion. The specified embedding $\iota$
maps the sum to $\mathbb C$ and induces the scalar extension for the
character, the trace of the coefficient representation at the diagonal
image of the rational entry. `regularCount_of_reverse` obtains finiteness
of the coefficient module from absolute irreducibility by
`finite_of_isIrreducible`.

The ambient Haar measures give mass one to the ordinary subgroup of the
tame level away from $p$ and to the extension subgroup of the test at $p$.
The ordinary and twisted orbital integrals use the compatible quotient
measures of the given orbital data. The corresponding centralizer measures
pull back to the prime-to-$p$ and $p$ factors of the rational centralizer.
Their product gives the finite adelic Haar measure. With counting measure
on the rational diagonal, the total mass of the compatible quotient is
`FiniteCentralizerQuotient.covolume`. The identity
`term_eq_card_levelOrbits` in the single-label calculation converts this
covolume times the two orbital integrals into the level orbit count,
retaining the relative multiplicity and the character factor.
