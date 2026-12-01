# Proof of joint admissibility of irreducible cuspidal subspaces

`adelicL2CuspidalJointAdmissibility` proves
`AdelicL2CuspidalJointAdmissibilityStatement`. Let `V` be an irreducible closed
invariant subspace of the cuspidal part of `L²([G])`, `L` an open subgroup of
`G(𝔸_f)` and `τ` a matrix representation of `K_∞` of size `m`. The tuples
`x_1, …, x_m` of `L`-fixed vectors of `V` with `R(k) x_i = ∑_j τ(k)_{ji} x_j` form a
submodule `S` of the `m`-fold product; the proof bounds its dimension.

If `S` is zero there is nothing to prove. Otherwise fix a nonzero coordinate `w₀` of
some tuple in `S`.

**Coordinates are finite vectors.** For a tuple in `S`, the `K_∞`-orbit of each
coordinate lies in the span of the `m` coordinates, and each coordinate is fixed by
`L`. Hence every coordinate lies in `V ⊓ canonicalL2FiniteSubmodule`.

**Realization.** `adelicL2FiniteVectorRealization` gives a linear map `j` from these
finite vectors to finite-level smooth functions on `G(𝔸)`. Each `j w` is an
automorphic representative of `w`, left invariant under the canonical rational
subgroup, and `j` is compatible with the action of `K_∞`, of `G(𝔸_f)` and of the
enveloping algebra of the archimedean Lie algebra. In particular every finite vector
of `V` is a smooth vector of the archimedean action.

**One central ideal.** Restrict the action to `V` by
`invariantSubmoduleRepresentation`; the restriction is topologically irreducible and
unitary, and each finite vector is smooth in `V` by
`isSmoothVector_invariantSubmodule`. By `adelicSmoothCenterActsByScalar` every
element `z` of the centre of the enveloping algebra acts by a scalar on the smooth
finite-level vectors of `V`. Let `P` be the ideal of central elements annihilating
`w₀`. The map `z ↦ z w₀` has image in the line through `w₀`, so `P` has finite
codimension. If `z ∈ P`, its scalar is zero because `w₀ ≠ 0`, so `z` annihilates
every finite vector of `V`.

The private lemma `envelopingAction_map` shows that a bounded intertwiner carries the
enveloping action on smooth vectors to the enveloping action on its image; it is
proved by induction on the enveloping algebra from
`SmoothIntertwiner.lieDerivative_map`. Applied to the inclusion of `V` it identifies
the action computed in `V` with the action computed in `L²([G])`. With the
enveloping compatibility of `j`, this gives `z · j w = 0` for every `z ∈ P` and every
finite vector `w` of `V`, and `finitePlotSmoothSlice_actualEnvelopingAction` passes
this to each archimedean slice.

**Level and profile.** The finite compatibility of `j` and the `L`-invariance of a
coordinate show that its representative is right invariant under `L`. The compact
compatibility and the linearity of `j` give
`φ_i(g k) = ∑_l τ(k)_{li} φ_l(g)` for the representatives `φ_i` of the coordinates,
so every right `K_∞`-profile of `φ_i` lies in the finite-dimensional span `E` of the
matrix coefficients of `τ`.

**Finiteness.** `groupSchemeCanonicalFixedProfileCuspidalFiniteness`, applied to the
ideal `P`, the level `L` and the profile space `E`, gives a finite-dimensional
subspace `W` of `L²([G])` containing every cuspidal class with such a representative.
All coordinates of all tuples in `S` lie in `W`, so `S` embeds linearly in the
`m`-fold product of `W`.

## Source

The statement is the admissibility assertion of Theorem 6.6.2 of Getz and Hahn,
*An Introduction to Automorphic Representations* (2024), printed pp. 170–171
(PDF pp. 184–185), for irreducible subrepresentations of the cuspidal part of
`L²([G])`; `AdelicL2CuspidalJointAdmissibilityStatement.md` explains the
correspondence. The proof there bounds `V_fin(σ)^{K^∞}` through the factorization
(6.25) and the admissibility of the archimedean and finite factors (Theorems 4.4.5
and 5.3.9). The Lean proof takes a different route, the one Getz and Hahn use for
cuspidal subspaces in the number-field case of the proof of Theorem 9.7.3, printed
p. 267 (PDF p. 279): vectors of a fixed level and fixed `K_∞`-types annihilated by
an ideal `J` of finite codimension in the centre of the enveloping algebra are
represented by cusp forms of the same level, types and ideal, and these form a
finite-dimensional space by Theorem 6.3.4, printed pp. 164–165 (PDF pp. 178–179).
Here the ideal is the ideal `P` above, which has finite codimension and annihilates
every finite vector of `V` by Segal's theorem that the centre acts by scalars on an
irreducible unitary representation (Harish-Chandra, Trans. Amer. Math. Soc. 75
(1953), §11), in the form `adelicSmoothCenterActsByScalar`; the
finite set of types is replaced by the span `E` of the matrix coefficients of `τ`.
Registered source `getz-hahn-2024-automorphic-representations`, SHA-256
`a125cf9c0f445972cbbd3552b4fb9905ca948108a05880f90eaa43558d09a507`.
