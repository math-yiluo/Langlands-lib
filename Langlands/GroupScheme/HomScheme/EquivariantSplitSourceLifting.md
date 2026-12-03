# Equivariant lifting of closed split-torus homomorphisms

Let `R` be a Noetherian Henselian local ring and `k` a field with a
surjective algebra map `R → k`. Let `Θ` be a finite group whose order is
a unit in `R`. Suppose `H` is a split torus and `G` a smooth affine
group scheme over `R`, with actions of `Θ` by group scheme automorphisms.
`Langlands.GroupScheme.HomScheme.EquivariantClosedSplitSourceLiftingStatement`
asserts that any equivariant closed immersion `i₀ : Hₖ ⟶ Gₖ` lifts to an
equivariant closed immersion `j : H ⟶ G` whose base change is exactly
`i₀`. The theorem `equivariantClosedSplitSourceLifting` proves the
statement at any universe `u`.

The theorem `exists_equivariant_closed_torus_lift` starts with a split
torus `T₀` over `k` carrying the action and an equivariant closed
immersion `i₀ : T₀ ⟶ Gₖ`. It constructs a split torus `T` over `R`, an
action on `T`, an equivariant isomorphism `q : Tₖ ≅ T₀` and an
equivariant closed immersion `j : T ⟶ G` with `jₖ = q.hom ≫ i₀`.

## Proof

For any universal relative Hom family, `parameterAction` constructs the
action on its parameter scheme. For each `t ∈ Θ`, precompose a
homomorphism with the inverse of `t` on the source and postcompose with
`t` on the target. These operations commute with restriction to any
test scheme by `evaluate_transport`. The universal family gives a
unique parameter endomorphism for this operation. Uniqueness verifies
the identity and multiplication laws. The equation for a fixed
parameter becomes the equivariance square after composing with the
source automorphism. This gives `parameterAction_fixed_iff`.

Smooth representability of the split-source Hom functor supplies a
smooth scheme with a fixed residue parameter corresponding to `i₀`.
The fixed-section theorem `exists_fixed_section` in
`Langlands.AlgebraicGeometry.HenselianFiniteFixedPointLifting` lifts
that parameter. Evaluation at the lifted parameter and naturality of
the canonical identity base-change isomorphism give the equivariant
homomorphism `j`. Compatibility of evaluation with composition gives
its exact residue map. The closed-immersion locus for `j` contains the
closed point by the hypothesis on `i₀`. An open subset of the spectrum
of a local ring containing the closed point is the whole spectrum, so
the homomorphism is a closed immersion over `R`.

For a supplied split residue torus, choose coordinates and take the
split torus with those coordinates over `R`. A residue automorphism
extends by its integral character map. Equality on the residue fibre
detects equality of split-torus homomorphisms because the local
spectrum is connected. Hence pullback is an isomorphism of
automorphism groups. Transport the action through `q` and this
isomorphism, then apply `equivariantClosedSplitSourceLifting`.

## Source

This is the step that lifts the equivariant inclusion of a split
residue torus in the proof of Proposition 12.2.4 in Kaletha and Prasad,
*Bruhat–Tits Theory: A New Approach* (2023), printed pp. 442–443. Their
proof uses the split-source Hom scheme and the action on homomorphisms
by precomposition and postcomposition. The Lean proof uses the fixed
section theorem locally on that scheme and detects closedness on the
special fibre by the open closed-immersion locus.
