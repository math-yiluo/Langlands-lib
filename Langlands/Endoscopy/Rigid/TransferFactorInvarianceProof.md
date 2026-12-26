# Proof: Kaletha's normalized factor (5.1) is invariant under conjugacy and isomorphisms

Module: `Langlands.Endoscopy.Rigid.TransferFactorInvarianceProof`.

The theorem

```lean
theorem Langlands.Endoscopy.Rigid.rigidFactorInvariance :
    RigidFactorInvarianceStatement.{u}
```

proves `Langlands.Endoscopy.Rigid.RigidFactorInvarianceStatement` of
`Langlands/Endoscopy/Rigid/TransferFactorStatement.lean`, with no hypothesis beyond those of
the statement, which is imported unchanged. The proof uses only the axioms `propext`,
`Classical.choice` and `Quot.sound`.

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), §5.3, formula (5.1) and Proposition 5.6 with its
proof, printed pp. 600–602. Kaletha writes (p. 602): "The invariance under isomorphisms of rigid
inner twists follows immediately from the fact that inv(δ, δ′) depends only on the isomorphism
class of δ′ in 𝒞_Z(δ)." The statement asks for two things, neither of which uses any property
of `iotaT`, of `Δ` or of a local invariant:

1. a value `v` of (5.1) (`IsRigidFactorValue`) for a rigid inner twist `(ψ, z) : G → G'` at
   `(γ, δ')` is a value at `(γ, x δ' x⁻¹)` for every `x ∈ G'(F)`;
2. for an isomorphism `(f, g₁) : (ψ₁, z₁) → (ψ₂, z₂)` of rigid inner twists
   (`RigidInnerTwist.Iso`), a value for `(ψ₁, z₁)` at `(γ, δ')` is a value for `(ψ₂, z₂)` at
   `(γ, f(δ'))`.

## Argument

A value is `v = a · b⁻¹` for terms `(a, b)` satisfying `IsRigidFactorTerms`. In both parts the
proof keeps `a`, `b` and every datum of `IsRigidFactorTerms` (the point `δ ∈ G(F)`, the tori,
`ζ_S`, `f`, `δ_H`, `κ`, the class `c`, `j̄`, `ṡ_S`) and replaces only the object
`δ̇' = (G', ψ, z, δ')` of `𝒞_Z(δ)` (`StableConjugate`), with conjugating element `g`
(`ψ(g δ g⁻¹) = δ'`). Two conditions of `IsRigidFactorTerms` mention this object: that its point
is the image of the new `δ'` in `G'(K)`, and that `κ_*(c) = inv(δ, δ̇')`. The second follows once
the new object has the same invariant `inv(δ, δ̇')` (`invariant`) as the old one.

**Part 1, conjugation by `x ∈ G'(F)`.** Let `x_K` be the image of `x` in `G'(K)`; it is fixed by
`Γ`. The new object is `conjStable t d` of `Langlands.Endoscopy.Rigid.SL2ConjugationReduction`
for `x_K`: its point is `x_K δ'_K x_K⁻¹`, which is the image of `x δ' x⁻¹` since extension of
coefficients is a group homomorphism, and its conjugating element is `ψ⁻¹(x_K) g`. That
construction asks that every `x_K⁻¹ σ(x_K)` be central and that `σ ↦ σ(x_K)` be locally constant;
both hold since `σ(x_K) = x_K`. By `invariantCocycle_conjStable`, the new invariant cocycle is
`w ↦ ψ⁻¹(x_K⁻¹ σ(x_K)) · g⁻¹ z(w) w(g)` with `σ` the image of `w`, and the first factor is
`ψ⁻¹(1) = 1`. So the two invariant cocycles are equal, and so are their classes.

**Part 2, an isomorphism `(f, g₁)`.** The new object is
`RigidInnerTwist.Iso.stableConjugate e d`: its point is `f(δ'_K)` and its conjugating element is
`g₁ g`.

- `f(δ'_K)` is rational because `f` is defined over `F`, so it commutes with the action of `Γ`
  (`affinePointsTarget_smul`); it is the image of `f(δ') ∈ G'₂(F)` because both are composites
  of the same morphisms of schemes.
- `ψ₂(g₁ g δ g⁻¹ g₁⁻¹) = f(ψ₁(g δ g⁻¹)) = f(δ'_K)` by the compatibility `ψ₂ ∘ Ad(g₁) = f ∘ ψ₁`
  of the isomorphism (`RigidInnerTwist.Iso.comm`).
- `σ ↦ σ(g₁ g)` is locally constant: the relation `z₂(w) = g₁ z₁(w) w(g₁)⁻¹`
  (`RigidInnerTwist.Iso.cocycle_eq`) gives `w(g₁) = z₂(w)⁻¹ g₁ z₁(w)`, so the pull-back of
  `σ ↦ σ(g₁ g)` to `W` is `w ↦ z₂(w)⁻¹ g₁ z₁(w) w(g)`, which is locally constant because `z₁`,
  `z₂` and `σ ↦ σ(g)` are. A function on `Γ` whose pull-back to `W` is locally constant is
  locally constant (`isLocallyConstant_of_comp_proj`, `W → Γ` being a quotient map).

The two invariants agree by `invariant_eq_of_iso` of
`Langlands.Endoscopy.Rigid.InvariantWellDefinedProof`, applied to the isomorphism `(f, g₁)`, the
old object and the new one, whose point is `f` of the old point by definition. (Directly: the
new cocycle is `(g₁ g)⁻¹ z₂(w) w(g₁ g) = g⁻¹ z₁(w) w(g)`.)

## Declarations

All are in the namespace `Langlands.Endoscopy.Rigid`.

- `smul_affinePointMap_ofId`: the image in `H(K)` of a point of `H(F)` is fixed by `Γ`; this is
  `GaloisPoint.conjugate_extend`.
- `inv_mul_smul_mem_center_of_fixed`, `isLocallyConstant_smul_of_fixed`: for `x` fixed by `Γ`,
  `x⁻¹ σ(x) = 1` is central and `σ ↦ σ(x)` is constant.
- `invariant_conjStable_of_fixed`: for `x ∈ G'(K)` fixed by `Γ`,
  `inv(δ, conjStable t d) = inv(δ, d)`. The two rigid cocycles are compared value by value
  through the subtype structure (`Subtype.ext`) and `invariantCocycle_conjStable`.
- `RigidInnerTwist.Iso.proj_smul_element`: `w(g₁) = z₂(w)⁻¹ g₁ z₁(w)`.
- `RigidInnerTwist.Iso.stableConjugate`, `RigidInnerTwist.Iso.stableConjugate_point`: the object
  `f(δ̇')` of `𝒞_Z(δ)` for `(ψ₂, z₂)` described above, and its point.
- `RigidInnerTwist.Iso.invariant_stableConjugate`: `inv(δ, f(δ̇')) = inv(δ, δ̇')`.
- `isRigidFactorTerms_conj_rational`: terms `(a, b)` at `(γ, δ')` are terms at
  `(γ, x δ' x⁻¹)`; the point condition is rewritten with `map_mul` and `map_inv` for extension
  of coefficients, and the invariant condition with `invariant_conjStable_of_fixed`.
- `isRigidFactorTerms_iso`: terms `(a, b)` for `(ψ₁, z₁)` at `(γ, δ')` are terms for `(ψ₂, z₂)`
  at `(γ, f(δ'))`; the point condition holds by associativity of composition of morphisms, and
  the invariant condition by `RigidInnerTwist.Iso.invariant_stableConjugate`.
- `rigidFactorInvariance`: introduces the binders of the statement, unpacks a value as
  `v = a · b⁻¹` and applies the two previous theorems to its terms, with the same `a` and `b`.
