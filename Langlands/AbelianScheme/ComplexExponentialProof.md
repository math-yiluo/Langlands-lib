# Proof of the exponential description of complex abelian schemes

`Langlands.AbelianScheme.complexExponentialStatement` proves the published
`ComplexExponentialStatement`. It uses `analyticExponential A` from
`ComplexExponentialObjects` for each object of `ComplexExponentialSystem` and
supplies naturality for every homomorphism of complex abelian schemes.

The objectwise construction gives a quotient onto the actual points in the
scheme-point topology, with discrete real-spanning kernel. It also supplies
analyticity of the local evaluations and identifies their derivatives at zero
with the algebraic tangent derivations in the chosen coordinates.

For a homomorphism `f`, `complexLocalValue_complexPointMap` identifies
evaluation after applying the point map with evaluation of the pulled-back
section. By `complexTangentValue_lieMap`, evaluating the Lie image of a
tangent vector on a germ on the target gives the original tangent vector
evaluated on the pulled-back germ. This applies
`Picard.tangentSpaceAtPointDerivationEquiv_dualMap` at the identity sections,
using the cotangent map `GroupScheme.cotangentMap` whose dual defines the Lie
map. The lemma `complexTangentValue_ext` uses representatives of stalk elements
by germs of local sections to detect equality of tangent vectors.

In `complexExponential_naturality_of_analytic`, let `φ` be the point map of
`f : A ⟶ B` and `ψ` the derivative at zero of the analytic homomorphism
`φ ∘ exp_A`. The identity chart derivative of `exp_B` gives the same derivative
for `exp_B ∘ ψ`, so `complexLieGroupHom_ext` identifies the two homomorphisms.
For each direction `x` and each section `b` near the identity of `B`, this
identity and the pullback formula give equal evaluations along the lines in
directions `x` and `ψ x`. Differentiating those evaluations with the two
normalization clauses shows that the Lie image of `coordinates_A x` equals
`coordinates_B (ψ x)`. Substituting this into the identity of homomorphisms
gives the required naturality. The lemma `analyticExponential_naturality`
applies this argument to the chosen objectwise exponentials.

J. S. Milne, *Introduction to Shimura Varieties*, §6, printed p. 319
(PDF p. 331), gives the tangent-space quotient by the period lattice before
Theorem 6.8. Proposition 6.5 on printed p. 318 (PDF p. 330) gives the analytic
linear lifts of pointed maps of complex tori. The Lean proof identifies the
linear lift of an algebraic homomorphism with its algebraic Lie map by the
stalk computation above. Literature ID
`arthur-ellwood-kottwitz-2005-harmonic-analysis-shimura`, SHA-256
`88ba9a23fa62e2f62f14af7a5a2a8ffb062be29fc4590bf39c60c173add0a8a7`.
