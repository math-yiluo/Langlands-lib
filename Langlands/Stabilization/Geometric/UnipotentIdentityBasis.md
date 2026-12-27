# Measured products at the identity parts

The unipotent return argument for J. Arthur, *A stable trace formula
III. Proof of the main theorems*, §9, pp. 128–131, uses the orbital
measure convention and the change of places in *A stable trace
formula I. General expansions*, §1, (1.4), and §2, pp. 30–34.
`IdentityBasis` records the support, transfer and stable tensor
properties used for that return at one enlargement.

`RawFamilies.identity_of_measures` considers an elliptic product
over an original unipotent index. If it were outside the enlarged
unipotent part, the assumed orbital ratio there and the measured
added class would identify its orbit with a product of two
classes. Product injectivity then identifies the original index
with the original orbital vector. The elliptic implication in the
unipotent product support statement gives a contradiction. This
uses orbital identification alone, independent of whether the
original class has a bounded rational elliptic representative.

`RawFamilies.identityBasis` combines this result with independence
on finite Hecke tests, interpolation on tensor parts and the rank
comparison on the given transfer blocks. The product laws use the
transfer rows statement. In the quasi-split case the supplied
height maps and normalizations on regular fibres give the regular
products. The Hecke realization then gives the normalizations
needed for the stable tensor formula.

`LeviData.identityParts` selects the unique identity parts in the
enlarged cases. Semisimple support and the identity equivalence
for the Levi embedding imply both that induction into the
original identity part sees only unipotent indices and that
induction of those indices vanishes on every other part.
`identityLevel` takes the given stable weights, and `identityInputs`
combines these constructions with the ordinary test expansions,
the transfer rows statement and the Hecke realization at a set
containing a finite place. The test expansions, trace data,
induction and product support statements and the geometric data
specified in the hypotheses remain inputs.
