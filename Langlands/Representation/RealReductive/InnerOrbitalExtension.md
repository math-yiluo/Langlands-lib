# Extension of invariant integrals for connected groups of inner type

`Langlands.RealReductive.InnerOrbital.extension` gives the conclusion of
`InvariantIntegralExtensionStatement` when the group is topologically connected
and of inner type. The input is a Schwartz function on the zero group whose
regular orbital integrals vanish for each theta-stable Cartan of strictly larger
split rank, with the compatible quotient measures in the statement. The extension
on the rho cover is smooth, agrees with the invariant integral on the regular
set and has finite Schwartz seminorms. Compact support of the input implies
compact support of the extension.

## The group hypothesis

The intermediate condition `DenseInner` requires inner type and Zariski density
of the identity component in the image of the given linear representation.
Density here means that an ambient polynomial vanishing on this component
vanishes on the image. Topological connectedness suffices for the density by
the homeomorphism `rangeEquiv`. The argument does not require the image to
equal all real points of an algebraic hull.

The extension proof uses three consequences of the earlier hypothesis
`IsConnectedRealPoints`. Each holds for `DenseInner`.

* Inner type is part of the hypothesis.
* A polynomial vanishing on any connected component vanishes on the group.
  As in `WeylDiscriminantPolynomial`, translate by a representative of that
  component. Left multiplication is linear on the ambient algebra, so the
  translated function is polynomial. Apply density on the identity component
  and translate back.
* The full Levi of a parabolic pair again satisfies `DenseInner`. Inner type
  follows from `ParabolicPair.leviGroup_isInnerType` and
  `adjointTorusCentralizerStatement`. The Levi image equals the centralizer of
  the split part inside the original image, by `centralizerRealReductive`.
  Choose a finite spanning subset of the split part. Commutation with the
  subset implies commutation with its span by linearity of the commutator.
  These generators commute, are symmetric for the involution and have all
  their real exponential curves in the image. The finite centralizer density
  lemma of `HullTorusCentralizerProof` therefore applies to the closed image.

## Reusing the analytic argument

`extension_of_weight` assembles the reductions with the original group hypothesis
and a uniform premise giving regular orbital weight integrability. Compact
approximation in the Schwartz submodule follows by taking real values of the
convergent extended seminorms and reversing the sign of the difference. The
compact test estimates and extension yield the elliptic Cartan result and its
parametric version. Levi reduction and constant term continuity give regularity.
Semiregular descent combines centralizer descent, the rank-one measure and the
signed denominator formula. The rank-one profile, regularity and compact
approximation then give the jump identity and hence the jump relation.
`invariantIntegralExtensionReduction` applies with these inputs.

The local tactic `replay_extension` constructs the proof of `dense_extension`
by substituting `DenseInner` and the three proofs above in this argument. It
traverses the dependencies in `Langlands.RealReductive`, including private
lemmas, reusing the original theorems whenever their types are unchanged.
For definitions it checks the body as well, since a proposition can change
while retaining type `Prop`. It substitutes at each occurrence's universe
levels, sharing the resulting auxiliary definitions and lemmas. Lean checks the
new bodies against their new types and the resulting proof against the stated
weaker-hypothesis theorem.

Finally `regularOrbitalConstantTerm`, constant term continuity and the elliptic
orbital weight bound on Levi groups give temperedness, which implies regular
orbital weight integrability. Applying `dense_extension` with that bound and
`of_connected` gives the result.
