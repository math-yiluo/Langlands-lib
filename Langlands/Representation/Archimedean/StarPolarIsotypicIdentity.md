# Isotypic polynomial identities for groups embedded as star-polar matrix groups

Module `Langlands.Representation.Archimedean.StarPolarIsotypicIdentity` (namespace
`Langlands.Archimedean`) proves the isotypic polynomial identities for a topological group that
embeds as a star-closed polar group of complex matrices, with `K` the preimage of the unitary
group.

## Main theorem

`hasIsotypicPolynomialIdentities_of_isStarPolar (ρ : G →* Matrix ι ι ℂ)
(hρ : Topology.IsEmbedding ρ) (hS : IsStarPolar (Set.range ρ))` gives, for a topological group `G`
with its Borel σ-algebra,

- `IsCompact (unitaryPreimage ρ : Set G)`, and
- `HasIsotypicPolynomialIdentities.{uE} μ (unitaryPreimage ρ)` for every measure `μ` on `G`.

Here `unitaryPreimage ρ` is the subgroup `{g | ρ g ∈ unitaryGroup ι ℂ}`, and
`Langlands.Group.StarPolarCyclic.IsStarPolar S` says that `S` is a group of invertible matrices,
stable under conjugate transpose, closed among invertible matrices, and that every `g ∈ S` has a
unitary `k ∈ S` with `g * star k` positive definite.

## Supporting results

- `testCoefficient ρ hρ S d I J : C(S, ℂ)`: the `(I, J)` entry of the Kronecker test matrix
  `testMatrix d (ρ g)` (the `d`-th Kronecker power of `diag(ρ g, conj ρ g)`), restricted to a set
  `S ⊆ G`; `continuous_doubled_apply` and `continuous_testMatrix_apply` give continuity.
- `testCoefficientAlgebra`: the span of all test coefficients is a unital star subalgebra of
  `C(S, ℂ)` (products of entries are entries of Kronecker products; the conjugate of an entry is
  the entry with the two summands of `ι ⊕ ι` swapped).
- `testCoefficientAlgebra_separatesPoints`: for injective `ρ` it separates points, through the
  entries with `d = 1`.
- `testCoefficient_detects_zero`: for injective `ρ` and compact `S`, a continuous linear
  functional on `C(S, ℂ)` that vanishes on all test coefficients is zero (Stone–Weierstrass,
  `ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`).
- `testOpHom d`: `testOp d` as a monoid homomorphism from matrices to operators on
  `EuclideanSpace ℂ (Fin d → ι ⊕ ι)`; `continuous_testOpHom_comp` gives joint continuity of
  `(g, z) ↦ testOp d (ρ g) z`.
- `unitaryPreimage`, `mem_unitaryPreimage`.

## Proof of the main theorem

`G` is second countable because it embeds in a space of matrices. `K = unitaryPreimage ρ` is
compact since its image `range ρ ∩ U(ι)` is compact (`IsStarPolar.isCompact_inter_unitary`) and
`ρ` is an embedding. The theorem then applies
`Langlands.Archimedean.hasIsotypicPolynomialIdentities_of_tests` to the test representations
`σ d = testOpHom d ∘ ρ`:

- adjoint stability: `star (ρ g) = ρ g'` for some `g'` (`IsStarPolar.star_mem`) and
  `testOp d (Xᴴ) = (testOp d X)†` (`testOp_conjTranspose`);
- cyclic vectors: `Langlands.Group.StarPolarCyclic.cyclicClaim (range ρ)` gives in each nonzero
  invariant subspace `W` a nonzero `v` with every `σ d g v` in the span `U` of the vectors
  `σ d k v`, `k ∈ K`; so `U` is invariant, contains `v` and lies in `W`;
- detection: each test coefficient is the matrix coefficient
  `g ↦ (EuclideanSpace.proj I) (σ d g (EuclideanSpace.single J 1))` of `σ d`, with input vector
  `EuclideanSpace.single J 1` and output coordinate functional `EuclideanSpace.proj I`, so
  `testCoefficient_detects_zero` gives `CompactCoefficientDetection`.

## Provenance

The detection argument follows the Library's
`Langlands.TraceFormula.ArchimedeanUnitary.polynomialTensorCoefficient_detects_zero` in
`Langlands.TraceFormula.ArchimedeanPolynomialTensorModels`, where the group is
`InfiniteAdelicGL F n` and the test representations are tensor powers of the direct sum of its
standard matrix action and the conjugate; here they are Kronecker powers of `diag(ρ, conj ρ)` for
an arbitrary embedding `ρ`.

In Knapp's proof of Theorem 8.1 (A. W. Knapp, *Representation theory of semisimple groups: an
overview based on examples*, 1986, printed pp. 206–207, PDF pp. 220–221, registered
`knapp-1986-representation-theory-semisimple-groups`), step (3) uses the space of all linear
combinations of matrix coefficients of all finite-dimensional representations of `G`: it is an
algebra closed under conjugation that separates points, so by Stone–Weierstrass a nonzero `f`
has `Φ(f) ≠ 0` for some finite-dimensional `Φ`, which may be taken irreducible because
finite-dimensional representations of `G` are fully reducible. The fixed family of Kronecker
test representations `σ d` is the family chosen for this proof instead. It needs no complete
reducibility, because the cyclic vectors are supplied in every nonzero invariant subspace, not
only in irreducible representations. These cyclic vectors come from the matrix recursion of
`Langlands.Group.StarPolarCyclic.cyclicClaim`, the counterpart here of Knapp's step (2), which
uses an Iwasawa decomposition `G = K A N` and an `A N`-eigenvector.
