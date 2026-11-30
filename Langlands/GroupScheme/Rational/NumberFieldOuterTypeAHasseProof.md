# The Hasse kernel for simply connected groups of outer type A

Module: `Langlands.GroupScheme.Rational.NumberFieldOuterTypeAHasseProof`.

`Langlands.GroupScheme.numberFieldOuterTypeAHasse` proves
`Langlands.GroupScheme.NumberFieldOuterTypeAHasseStatement.{u}` for every universe `u`,
with exactly the hypotheses of that statement (module
`Langlands.GroupScheme.Rational.NumberFieldHasseKernelTypeReduction`). For a number field
`F` and a simply connected absolutely almost-simple group of outer type `A_n` over `F`,
every cocycle on a finite Galois field cover of `F` that is trivial after pullback to the
full cover at every place is trivial.

## Proof

The proof composes results of the Library; it adds no new argument.

1. The unitary embedding theorem `Langlands.CentralSimple.NumberFieldUnitaryEmbeddingStatement`
   follows from `Langlands.CentralSimple.numberFieldUnitaryEmbeddingReduction` applied to
   - Landherr's theorem `Langlands.CentralSimple.numberFieldLandherr`
     (module `Langlands.Algebra.CentralSimple.NumberFieldLandherr`);
   - the local-global principle for embeddings of fields,
     `Langlands.CentralSimple.numberFieldLocalGlobalEmbedding`
     (module `Langlands.Algebra.CentralSimple.NumberFieldLocalGlobalEmbeddingProof`);
   - conjugacy of maximal subfields after scalar extension,
     `MaximalSubfieldConjugacyStatement`, obtained as
     `maximalSubfieldConjugacy_of_etaleOverField maximalEtaleConjugacyOverField`
     (modules `Langlands.Algebra.CentralSimple.MaximalSubfieldProductReduction` and
     `Langlands.Algebra.CentralSimple.MaximalEtaleConjugacyDescent`): the extended center
     is split into field factors and conjugacy of maximal étale embeddings over each
     factor is applied;
   - the global twist class, `Langlands.CentralSimple.numberFieldUnitaryEmbeddingClass`
     (module `Langlands.Algebra.CentralSimple.NumberFieldUnitaryEmbeddingClassProof`).
2. The existence of a locally embeddable unitary torus with prescribed norm,
   `Langlands.CentralSimple.NumberFieldUnitaryNormTorusStatement`, follows from
   `Langlands.CentralSimple.numberFieldUnitaryNormTorusReduction` applied to
   - local embeddings at almost all places,
     `Langlands.CentralSimple.numberFieldUnitaryAlmostAllEmbedding`;
   - regular local unitary solutions, `Langlands.CentralSimple.numberFieldUnitaryRegularLocal`;
   - the unitary root neighborhoods, `Langlands.CentralSimple.numberFieldUnitaryLocalRootNeighborhood`;
   - a place forcing irreducibility of conjugate-reciprocal polynomials,
     `Langlands.Global.conjugateReciprocalIrreduciblePlace`.
3. `Langlands.CentralSimple.numberFieldUnitaryNormReduction` combines the two results of
   steps 1 and 2 into the unitary norm theorem
   `Langlands.CentralSimple.NumberFieldUnitaryNormStatement.{u}`.
4. `Langlands.GroupScheme.numberFieldOuterTypeAHasseReduction`, applied to the presentation
   `Langlands.GroupScheme.outerTypeAUnitaryAlgebraPresentation` (module
   `Langlands.GroupScheme.SimplyConnected.OuterTypeAUnitaryAlgebraPresentationProof`), to
   `numberFieldLandherr` and to the unitary norm theorem of step 3, gives the target.

The reduction in step 4 transports the locally trivial cocycle on the cover `L/F` to the
special unitary group `SU(B, τ)` of a central simple algebra `B` over a separable quadratic
extension `E/F` with a unitary involution `τ`. The argument then runs through
`Langlands.GroupScheme.Rational.NumberFieldUnitaryAlgebraHasse`:

- Hilbert's Theorem 90 for the finite algebra `L ⊗[F] B` gives a primitive `q`, a unit of
  `L ⊗[F] B`, of the cocycle in the units of `B`.
- The cocycle values `c` satisfy `c τ_L(c) = 1` and `Nrd(c) = 1`. Hence the symmetric unit
  `q⁻¹ τ_L(q⁻¹)` and the relative reduced norm `Nrd(q⁻¹)` are fixed by `Gal(L/F)`. They
  descend to a symmetric unit `y` of `B` and a unit `z` of `E`.
- Local triviality gives, at every place `v`, a unit `x_v` with `y = x_v τ(x_v)` and
  `Nrd(x_v) = z`.
- Landherr's theorem gives a unit `x` of `B` with `y = x τ(x)`.
- The unitary norm theorem, applied to `z · Nrd(x)⁻¹` with the local solutions `x⁻¹ x_v`,
  gives a unit `w` with `w τ(w) = 1` and `Nrd(w) = z · Nrd(x)⁻¹`.
- Then `xw` satisfies `y = (xw) τ(xw)` and `Nrd(xw) = z`. So `q · (1 ⊗ xw)` is a special
  unitary primitive with the same coboundary, and the cocycle is trivial over `L`.

## Sources

The route is that of Platonov and Rapinchuk, *Algebraic Groups and Number Theory* (1994),
§6.7, printed pp. 359–368, source `platonov-rapinchuk-1994-algebraic-groups-number-theory`
(Landherr's theorem, Theorem 6.27, and the unitary norm theorem, Theorem 6.28), and of
Kneser, *Lectures on Galois Cohomology of Classical Groups* (1969), §5, source
`kneser-1969-galois-cohomology-classical-groups`. The presentation of the group as
`SU(B, τ)` is Theorem 26.9 of Knus, Merkurjev, Rost and Tignol, *The Book of Involutions*.
