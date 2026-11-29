# The local finite-image reduction for compatible Henniart candidates

`Langlands.Henniart.candidatePairFiniteImageReduction` proves
`CandidatePairFiniteImageReductionStatement` at independent levels `uK`, `uW`
and `uV`. For a σ-lift-certified weak cyclic base change from \(L\) to \(M\), it
deduces (CI1) on a Weil class of finite image from the existence of compatible
pairs of candidates and from candidate existence. The stable-image step
implements the specialization of Henniart's construction at the trivial
unramified twist (Henniart 2000, §§4.1–4.4).

The proof chooses a list representing the multiset of Weil restriction
constituents. It takes continuous representatives for the class over \(L\)
and for each list entry over \(M\). `IsRestrictionDecomposition` supplies an
intertwining equivalence between the restriction of the first representative
and the direct sum of the latter representatives. Restriction and the
equivalence preserve finite image. Projecting the sum action to each summand
then gives finite image for every constituent. The local Weil Galois-type
criterion supplies a finite Galois factoring for each of these continuous
representatives, which also have unitary realizations.

`IsStableImage.exists_quotient` supplies a finite factoring map for the stable
value over \(L\) and one for each list entry over \(M\). Over \(M\) the proof
forms the diagonal map into the product of these finite groups and restricts
its codomain to its image. This gives a surjective common finite quotient.
The coordinate maps recover the individual factoring maps, so the candidate
at this quotient evaluates each constituent to its stable image.

The proof uses the same intertwining equivalence in the exact Grothendieck
group of continuous Weil representations. The direct sum is continuous by
the open-inertia-kernel criterion. Its class is the sum of the constituent
classes, by splitting off the first summand and applying exact additivity
inductively. The injectivity of `Weil.realizeExact_includeUnitary_injective`
therefore identifies the upstairs witness of candidate compatibility with the
sum of the corresponding upstairs domain elements. Linearity of the upstairs
candidate sends that sum to the sum of the stable images.

For a finite-image basis class, `Extension.rankExtensionBasis_eq` applied
at \(z=1\) identifies the image of its rank extension in the supercuspidal
lattice with the generator obtained from its stable image. The twists on both
sides are trivial, and unramified-twist independence follows from candidate
existence and common-closure reciprocity. With these identifications, the
candidate compatibility equation is an equality of sums of rank-tagged
generators. Each coordinate of a sum is the multiplicity of that generator.
The positive-rank tag is injective, and indexing by list position keeps every
occurrence. The equality thus gives the required equality of multisets.
