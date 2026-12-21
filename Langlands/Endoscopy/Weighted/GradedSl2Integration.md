# A bounded cocharacter for a graded `sl₂`-triple

`Langlands.Endoscopy.Weighted.GradedSl2Integration` states
`GradedNilpotent.GradedSl2IntegrationStatement`. It gives the cocharacter
required to apply `grade_bracket_of_bounded_weights` to a graded triple.
The module contains no proof.

## Statement

Let `k` be a finite field of characteristic `p` and `G` a connected reductive
`k`-group. Assume `WaldspurgerGood N p` and that the split rank of `G` over
`AlgebraicClosure k` is at most `N`. Let `m` be a positive integer prime to
`p` and `a` an action of `μ_m` on `G` by automorphisms over `k`. As in
`GradedNilpotentRaising`, `grade a r` is the weight space of `ζ ↦ ζ^r`
on `Lie(G)(k)` for `r ∈ ℤ/m`.

Let `j : C ⟶ G` be a closed subgroup representing the fixed subgroup of `a`,
with `C` smooth and affine over `k`. Write `G₀ = identityComponent C` and
`ι = identityComponentι C ≫ j`. For any `r`, take `H`, `X`, `Y` in
`Additive (lieKernel G k)` satisfying the following conditions.

* `H ∈ grade a 0`, `X ∈ grade a r` and `Y ∈ grade a (-r)`.
* `X ∈ Geometry.Building.cocharacterPositiveLie ν` for some `k`-cocharacter
  `ν` of `G`.
* `IsSl2Triple H X Y` holds. This means `H ≠ 0`, `[X,Y] = H`, `[H,X] = 2X`
  and `[H,Y] = −2Y` for the Lie bracket from `Langlands.GroupScheme.Lie.FieldAlgebraLie`.

The conclusion is that there exists a `k`-cocharacter `χ : 𝔾_m ⟶ G₀`
with the following properties for `λ = χ ≫ ι`.

1. `Lie.cocharacterLieVector λ = H`. The differential of `λ` sends the
   standard tangent vector `1` of `𝔾_m` to `H`.
2. `X ∈ weightSpace λ (Gm.powerHom _ 2)`. The adjoint action of `λ` on `X`
   has character `t ↦ t²`.
3. For every integer `w` with `p ≤ |w|`, the space
   `weightSpace λ (Gm.powerHom _ w)` in `Lie(G)` is zero.

These are weights of group schemes, so the characters retain their integer
indices even over a finite field. In particular, condition 2 specifies an
integer weight beyond the eigenvalue of `ad H` in `k`.

## Origin and scope

See Waldspurger, *Endoscopie et changement de caractéristique*, §1.1, p. 6,
§2.9, Lemmes 2.9.1–2.9.2, pp. 26–27, and §2.10, proof of Lemme 2.10.2,
p. 28 (`waldspurger-endoscopie-changement-caracteristique-preprint`, SHA-256
`17e707c396eeab61417f72e2b936ec7ab91a572c03284937c11a558c759d695b`).
Waldspurger lifts the triple to `φ : SL₂ → G` and uses the image of the
diagonal torus. Restriction along `t ↦ diag(t,t⁻¹)` gives the differential
in condition 1. Equivariance of `dφ` gives condition 2 because that torus
acts by `t²` on the upper triangular root vector.

The proposition isolates the cocharacter and leaves open how it is
constructed. It quantifies over every triple satisfying the stated bracket,
grade and contraction assumptions. Waldspurger starts with a triple from
Lemme 2.9.1, which also specifies nilpotence of `Y` and semisimplicity of `H`.
The proposition requires neither as a separate hypothesis.

The factorization through `G₀` requires the cocharacter to be fixed by
`μ_m`. Knowledge that `H` has grade zero alone does not give this conclusion
by differentiation. For example, the distinct cocharacters `t ↦ t` and
`t ↦ t^(1+p)` of `𝔾_m` have the same differential. One possible route is
to construct a lift compatible with the action on the triple
`(H, X, Y) ↦ (H, ζ^r X, ζ^(−r) Y)`. On `SL₂` the corresponding automorphism
is conjugation by `diag(ζ^r,1)`, which fixes the diagonal cocharacter.
Equivariance would then give the factorization through `C`, and connectedness
of `𝔾_m` gives the factorization through `G₀`. The statement assumes no
uniqueness of lifts.

Condition 3 is an additional explicit bound for the representation argument
of Lemme 2.9.2. For instance, it would follow if, over an algebraic closure,
the cocharacter had labels in `{0,1,2}` on a system of simple roots. Each
positive root would have weight at most twice its height, hence at most
`2(h−1)` for the largest component Coxeter number `h`. Negative roots give
the opposite weights, and the toral part has weight zero. For a nonempty root
system the Coxeter test in `WaldspurgerGood` gives `3(h−1) < p` at the
specified rank. For an empty root system only weight zero occurs. Finding a
cocharacter with the required bound remains part of the assertion.

With `[X,Y] = H`, conditions 1–3 give the inputs to
`grade_bracket_of_bounded_weights` in `GradedSl2Surjectivity`. That lemma
uses just the vanishing for `w ≥ p` and provides the bracket conclusion of
`GradedAssociatedCocharacterStatement` for this `X` and `χ`.
