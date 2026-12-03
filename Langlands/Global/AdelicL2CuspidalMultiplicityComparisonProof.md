# Algebraic and Hilbert cuspidal multiplicities

The theorem `Langlands.Global.adelicL2CuspidalMultiplicityComparison` proves
`AdelicL2CuspidalMultiplicityComparisonStatement`. Restriction to finite vectors is a
complex linear equivalence from the bounded adelic intertwiners to the algebraic
intertwiners, and the two spaces have the same finite dimension.

The proof uses the reduction
`adelicL2CuspidalMultiplicityComparison_of_generation_coverage` with the inputs
`Langlands.Geometry.Manifold.oneParameterSubgroupGeneration.{0, 0}` and
`infiniteAdelicCompactComponentCoverage.{0}`. In a finite-dimensional real Lie group,
the values of smooth one-parameter subgroups generate the identity component. For
the archimedean points of a connected reductive group over a number field, every
maximal compact subgroup meets every connected component. Both properties enter
`adelicL2CuspidalAlgebraicIrreducibility_of_generation_coverage`, which gives
irreducibility of the finite vectors of a cuspidal irreducible Hilbert subspace, and
`adelicL2CuspidalEquivalenceReflection_of_generation_coverage`, which lifts an
isomorphism of the finite-vector modules to a unitary equivalence of the Hilbert
subspaces.

## Finite vectors and restriction

Write `E = L²([G])`, `R` for the right action by bounded operators, and `π` for its
restriction to the archimedean points. Let `S` be the cuspidal subspace and
`Fn = canonicalL2FiniteSubmodule hG K`. For an irreducible closed invariant subspace
`V ≤ S`, put `V_fin = V ⊓ Fn`. The two intertwiner spaces are denoted by `HomL2` and
`HomAlg` as in the statement.

The finite vectors are stable under `K_∞` and `G(𝔸_f)`. This uses commutation of the
archimedean and finite actions and stability of the smooth vectors for the finite
action. `adelicL2FiniteVectorSmoothness` gives archimedean smoothness on `V_fin`, and
`adelicL2FiniteVectorEnveloping` gives stability under the real Lie derivatives. In
particular, the pair conditions for an algebraic intertwiner express commutation with
all three actions on `V_fin`.

A bounded operator on `E` commuting with all `R(a)` takes finite vectors to finite
vectors. It maps the span of the `K_∞`-translates of a vector onto the corresponding
span for its image, and each open finite-adelic subgroup that fixes the vector also
fixes its image. `SmoothIntertwiner.isSmoothVector_map` and
`SmoothIntertwiner.lieDerivative_map` give preservation of smoothness and commutation
with the real Lie derivatives on smooth vectors.

For every closed invariant subspace the orthogonal projection commutes with `R(a)`,
since the adjoint of `R(a)` is `R(a⁻¹)` and both preserve the subspace
(`starProjection_apply_comm_of_adjoint_invariant`). Given a bounded intertwiner `T`
from `V` to `S`, precomposition with the projection onto `V` gives an operator on `E`
commuting with all translations. It agrees with `T` on `V`. The preceding properties
show that restriction gives a linear map `res : HomL2 →ₗ[ℂ] HomAlg`. If its value at
`T` is zero, the extended operator vanishes on `V_fin`, which is dense in `V` by
`subset_closure_canonicalL2FiniteVectors`. Continuity then gives `T = 0`.

## Schur's lemma on the finite vectors

The kernel of a module map from `V_fin`, viewed inside `E`, is stable under the three
actions. By algebraic irreducibility, any module map vanishing at a nonzero vector
vanishes on all of `V_fin`.

Consider a module endomorphism `Φ` of `V_fin`. For `V_fin = 0` one can take the scalar
to be zero. Otherwise choose a nonzero `y₀ ∈ V_fin` and an open subgroup `L` of
`G(𝔸_f)` fixing it. The span `W₀` of its `K_∞`-orbit is finite-dimensional, lies in
`V`, and is fixed by `L`. A basis `b` of `W₀` determines a matrix representation `τ`
of `K_∞` with `R(k) b_i = ∑ j, τ(k)_{ji} b_j`. Joint admissibility
(`adelicL2CuspidalJointAdmissibility`) gives a finite-dimensional space of tuples of
vectors of `V` fixed by `L` and transforming by this same formula. Each component of
such a tuple is finite because its `K_∞`-orbit lies in the span of the tuple. The
space contains the nonzero basis tuple `b` and is preserved by componentwise
application of `Φ`.

An eigenvector of this complex linear endomorphism of the tuple space has a nonzero
component `v_i` with `Φ v_i = c • v_i` for some `c : ℂ`. The difference of `Φ` and `c`
times the inclusion is a module map by linearity of the Lie derivatives on smooth
vectors. Its kernel contains `v_i`, so `Φ` acts by `c` on all of `V_fin`.

## Extension of algebraic intertwiners

`canonicalFullAEL2CuspidalDiscreteDecomposition` expresses `S` as the closed span of
a pairwise orthogonal family of irreducible closed invariant subspaces `P`, each unitary
equivalence class occurring finitely often. The subfamily equivalent to `V` is finite.
If it has a member `P₀`, it is the entire equivalence class of `P₀` in the family by
composition of equivalences. For each member of this subfamily, choose a unitary
intertwiner `U_P : P ≃ V` and let `J_P : V → E` be its inverse followed by inclusion.
`intertwining_inverse` gives the intertwining law for `J_P`, which takes values in `S`.

For `Φ ∈ HomAlg` and any summand `P`, let `Q_P` be orthogonal projection onto `P`. Then
`Q_P ∘ Φ` is a module map with values in `P ⊓ Fn` because the projection commutes
with translations and with Lie derivatives on smooth vectors. If it takes a nonzero
value, its kernel is zero and its range is all of `P ⊓ Fn` by algebraic irreducibility.
Equivalence reflection applied to this linear isomorphism gives a unitary equivalence
between `V` and `P`. Thus `Q_P ∘ Φ` vanishes for every summand inequivalent to `V`.

For a summand equivalent to `V`, the operator `U_P` composed with projection onto `P`
and inclusion of `V` commutes with translations. Composing this operator with `Φ` gives
an endomorphism of `V_fin`, so Schur's lemma makes it scalar. Applying the inverse
unitary equivalence identifies `Q_P ∘ Φ` with `c_P` times the restriction of `J_P`.

For each input vector, `eq_sum_starProjection_of_dense` recovers the value of `Φ`
from the sum of its projections to the finitely many equivalent summands. Hence `Φ`
is the restriction of the bounded intertwiner `∑ P, c_P • J_P`. This proves that
`res` is surjective and that `HomAlg` lies in the span of the finitely many restricted
`J_P`. The proof uses `LinearEquiv.ofBijective` to turn `res` into the required
equivalence and `LinearEquiv.finrank_eq` to obtain the equality of dimensions.

## Source correspondence

Getz and Hahn, *An Introduction to Automorphic Representations* (2024), give the
finite and equal multiplicities in Theorem 6.5.3 (printed p. 169, PDF p. 183) and
Theorem 9.7.3 (printed p. 265, PDF p. 277). Their proof derives the equality from the
isotypic finite-vector identity (9.40) on printed p. 266 (PDF p. 278). The Lean
proposition expresses multiplicities by dimensions of intertwiner spaces in the
canonical Hilbert model. Its algebraic maps have values in the smooth finite vectors
of the cuspidal subspace. The correspondence with the smooth automorphic-form convention
of Borel and Jacquet, *Automorphic forms and automorphic representations* (1979),
§§4.1–4.2 (printed pp. 194–195, PDF pp. 189–190), is explained in the
[statement Markdown](AdelicL2CuspidalMultiplicityComparisonStatement.md).

The Lean proof constructs the restriction isomorphism using the individual projections
of the discrete decomposition, corresponding to Getz–Hahn Corollary 9.1.3 (printed
p. 241, PDF p. 253). The admissibility and algebraic irreducibility inputs correspond
to Theorem 6.6.2 (printed pp. 170–171, PDF pp. 184–185). The Schur argument uses joint
admissibility for the transforming tuples of a single compact orbit span at an open
finite-adelic level. Equivalence reflection corresponds to Theorems 6.6.2 and 6.6.4
(printed pp. 170–172, PDF pp. 184–186), and density of `V_fin` corresponds to the first
assertion of Lemma 9.7.2 (printed p. 264, PDF p. 276).

Registered sources are `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`, and
`borel-jacquet-1979-automorphic`, SHA-256
`3b9fe0145da81d870ef8967be83635cd440a2581fe043e64e63324e22dec4db5`.
