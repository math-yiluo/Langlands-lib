# Proof of the adjoint-torus lattice criterion for a quasi-split apartment

The source is Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
`kaletha-prasad-2023-bruhat-tits-new-approach` (SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`).
The adjoint-torus assertion of Lemma 6.4.10 is on printed pp. 227–228
(PDF pp. 258–259). Proposition 7.11.4(2)–(3) uses this lattice criterion
on printed pp. 279–280 (PDF pp. 310–311).

`QuasiSplitAdjointTorusLattice.quasiSplitAdjointTorusLattice` proves
`QuasiSplitAdjointTorusLatticeStatement`. The base field has a surjective
integer valuation with Henselian valuation ring. The torus of the
Galois-compatible pinning `P` over the finite Galois extension `K/k`
represents the centralizer of the maximal split torus `B.S` and is a
closed subgroup of `G`. For each `w : V B.S`, the theorem identifies
`B.IsAdjointTorusTranslation hH P hj w` with
`B.IsRootFieldLatticeTranslation hv hH P hj w`.

Kaletha and Prasad use the decomposition of the adjoint torus into induced
tori indexed by Galois orbits of absolute simple roots. The proof uses
the corresponding description of its rational points in
`IsAdjointTorusTranslation` as Galois-equivariant families `c : Δ → Kˣ`
on the absolute simple roots `Δ` of `P`.

## Absolute simple roots and their restrictions

`simpleChar P t` transports the absolute simple root `t` along
`P.torusIso` to a character on the base change of the descended torus.
`simpleChar_linearIndependent` transports linear independence over `ℤ`
from `RootPairing.Base.linearIndepOn_root`, and `coeff_eq_of_sum_eq`
gives uniqueness of the coefficients. By the pinning's `action_root`
field, Galois acts on these characters by permuting the simple roots.
Thus `galoisRepresentation_sum` sends the coefficients `m t` of a
combination of simple roots to `m (σ⁻¹ t)`.

`simpleRestriction B P hj t` restricts `simpleChar P t` to `B.S` using
`SimpleRootFiber.restrictCharacter`. Since `B.S` is split, its character
base change is injective, so `eq_simpleRestriction_of_baseChange`
identifies any character with the same base change as this restriction.
The restrictions are constant on Galois orbits by
`simpleRestriction_action`. The transported pinning root datum supplies
`simpleChar_mem_roots`, and `SimpleRootFiber.restrictCharacter_root_mem`
gives `simpleRestriction_mem` using the centralizer hypothesis.

To prove `simpleRestriction_nondivisible`, suppose the restriction of
`simpleChar P t` equals `2 • c` for a relative root `c`. The proof lifts
`c` to an absolute root `γ` using
`mem_roots_iff_exists_splittingField_restriction` and expresses `γ`
in the absolute simple roots using
`SplitPinning.mem_span_simpleRoots_of_torusIso`. Now `simpleChar P t`
and `2 • γ` have the same restriction. The closed subgroup hypothesis
allows the proof to use `B.S` as the largest split subtorus of the torus
of `P`, so `IsLargestSplitSubtorus.galoisOrbitSum_eq_of_restrict_eq`
gives equality of the sums over `Gal(K/k)`. The left sum has total
simple-root coefficient `|Gal(K/k)|`. On the right every Galois
automorphism permutes the coefficients of `2 • γ`, so its total is an
even multiple of `|Gal(K/k)|`. By uniqueness of the integral
coefficients, cancelling the group order equates `1` with an even
integer, which `galoisOrbitSum_simpleChar_ne` rules out.

## The two inclusions

For `isRootFieldLatticeTranslation_of_isAdjointTorusTranslation`, take a
Galois-equivariant family `c` with the required valuations on the absolute
simple roots. For a relative root `a` and any absolute lift `β`, write
`β = ∑ t, m t • simpleChar P t`. Restriction gives
`a = ∑ t, m t • simpleRestriction B P hj t`. If `σ` fixes `β`,
uniqueness of coefficients gives `m ∘ σ⁻¹ = m`. Equivariance of `c`
then shows that the product `x = ∏ t, c t ^ m t` is fixed by `σ`.
By `mem_rootOrbitField_iff`, `x` therefore lies in the field of
definition of `β`. Its valuation is the sum of the valuations of
the factors with their exponents, which is `a(w)`. Lean computes
this using `henselianUnitsOrder` and transports the valuation to the
root field by `henselianSeparableAddValuation_algHom`. The value
group formula `henselianValueStep_spec` gives the required integer
multiple of `henselianValueStep`. The argument applies to every
relative root with an absolute lift.

For `isAdjointTorusTranslation_of_isRootFieldLatticeTranslation`,
apply the lattice condition to the nondivisible restriction of each
absolute simple root `t`, using `simpleChar P t` as its lift.
`henselianValueStep_spec` realizes the value of the restriction at `w`
by a nonzero element `y t` of the root field. By
`mem_rootOrbitField_iff`, `y t` is fixed by the stabilizer of `t`.
Choose a representative `r` of each Galois orbit with `orbitRep`
and an automorphism `τ t` carrying `r` to `t`. Put
`c t = τ t (y r)`. For any `σ`, the automorphisms `σ * τ t` and
`τ (σ t)` differ on the right by an element fixing `r`, which also fixes
`y r`. This gives `c (σ t) = σ (c t)`. Galois invariance of the
prolonged valuation gives `ω(c t) = ω(y r)`, and `r` and `t` have the
same restriction, so `c` has the prescribed valuations.

`quasiSplitAdjointTorusLattice` combines the inclusions, using the
smoothness of `G` from `B.isConnectedReductive` and deriving affineness
and local finite type of the torus of `P` from the closed subgroup
hypothesis.
