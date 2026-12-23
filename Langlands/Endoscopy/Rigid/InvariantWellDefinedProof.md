# Proof that `inv(δ, δ̇')` is well defined

This module proves the Library statement
`Langlands.Endoscopy.Rigid.InvariantWellDefinedStatement` from
`Langlands.Endoscopy.Rigid.InnerTwistStatement`, in an arbitrary universe `u`:

```lean
theorem Langlands.Endoscopy.Rigid.invariantWellDefined :
    InvariantWellDefinedStatement.{u}
```

Source: T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), §5.1, printed p. 593 (PDF p. 36): "the class
of this element in `H¹(u → W, Z → S)` is independent of the choice of `g`, and ... it
remains unchanged if we replace `(G', ψ', z', δ')` by an isomorphic object of `𝒞_Z(δ)`".
Kaletha says only that "one checks easily" this. The module writes the check out.

The statement: let `(f, g₀) : (ψ₁, z₁) → (ψ₂, z₂)` be an isomorphism of rigid inner twists
of `G` realized by a central `z : Z → G` (`RigidInnerTwist.Iso`). Let `δ̇'₁`, `δ̇'₂` be
objects of `𝒞_Z(δ)` over these twists (`StableConjugate`), with points `δ'ᵢ` and chosen
`gᵢ ∈ G(K)` such that `ψᵢ(gᵢ δ gᵢ⁻¹) = δ'ᵢ`. If `f(δ'₁) = δ'₂` on `K`-points, then
`invariant hz hsurj d₁ = invariant hz hsurj d₂`. Independence of the choice of `g` is the
case `t₁ = t₂` with `(f, g₀) = (id, 1)`. The statement module is imported unchanged and the
proof adds no hypothesis. It uses only the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Argument

Write `cᵢ(w) = gᵢ⁻¹ zᵢ(w) w(gᵢ)` for the invariant cocycles, with values in the centralizer
`S(K)` of `δ` in `G(K)` (`pointCentralizer δ`). Put `s = g₂⁻¹ g₀ g₁`.

1. `s` centralizes `δ`. By the compatibility `ψ₂ ∘ Ad(g₀) = f ∘ ψ₁` of the isomorphism,
   `ψ₂(g₀ g₁ δ g₁⁻¹ g₀⁻¹) = f(ψ₁(g₁ δ g₁⁻¹)) = f(δ'₁) = δ'₂ = ψ₂(g₂ δ g₂⁻¹)`. Since `ψ₂` is
   injective on `K`-points, `g₀ g₁ δ g₁⁻¹ g₀⁻¹ = g₂ δ g₂⁻¹`, that is, `s δ s⁻¹ = δ`.
2. `s` conjugates `c₁` into `c₂`. From `z₂(w) = g₀ z₁(w) w(g₀)⁻¹`:
   `c₂(w) = g₂⁻¹ g₀ z₁(w) w(g₀)⁻¹ w(g₂) = s c₁(w) w(s)⁻¹`.

So `c₁` and `c₂` are cohomologous in `Z¹(u → W, Z → S)` and have the same class.

## Declarations

All are in the namespace `Langlands.Endoscopy.Rigid`. The lemmas assume `[IsGalois F K]`,
the instance with which `invariant` is defined.

- `invariantCocycle_apply`: the value of `invariantCocycle hz hsurj d` at `w`, read in
  `G(K)`, is `d.conj⁻¹ * t.cocycle.val.val w * W.proj w • d.conj`. This holds by `rfl`.
- `StableConjugate.conj_conj_eq`: step 1 before conjugating back,
  `g₀ (g₁ δ g₁⁻¹) g₀⁻¹ = g₂ δ g₂⁻¹`. It applies the injectivity of the group isomorphism
  `isoPoints t₂.iso` and rewrites with `RigidInnerTwist.Iso.comm`, the two `conj_eq` fields
  and the hypothesis `f(δ'₁) = δ'₂`.
- `StableConjugate.transition_mem`: `g₁⁻¹ g₀⁻¹ g₂ = s⁻¹` lies in `pointCentralizer δ`. From
  `conj_conj_eq`, `s⁻¹ δ s = δ` follows by the `group` tactic. This is turned into the
  commutation `δ s⁻¹ = s⁻¹ δ` that `Subgroup.mem_centralizer_iff` asks for.
- `invariant_eq_of_iso`: the two classes agree. The relation `rigidSetoid` is the pullback
  of `TwistedConjugacy.cohomologySetoid`, which relates `c₁` to `c₂` when
  `c₂(w) = a⁻¹ c₁(w) w(a)` for some `a` in the coefficient group. The proof applies
  `Quotient.sound` with `a = s⁻¹ = g₁⁻¹ g₀⁻¹ g₂`, as an element of the centralizer by
  `transition_mem`. The required identity is checked in `G(K)`, through `Subtype.ext`. The
  action of `W` on the centralizer is that of `Γ` through `W.proj`, applied to the underlying
  element. After `invariantCocycle_apply` and `RigidInnerTwist.Iso.cocycle_eq`, the identity
  follows from `smul_mul'`, `smul_inv'` and the `group` tactic.
- `invariantWellDefined`: introduces the binders of the statement and applies
  `invariant_eq_of_iso`. The instance `IsGalois F K` comes from `IsSepClosure F K` and
  characteristic zero, by instance search, as in the statement.

Forming `invariant` uses `hz`, `hsurj` and the fields `rational` and `smooth` of
`StableConjugate`. Beyond that, the argument uses only the fields `conj` and `conj_eq` of
the two objects and the fields `element`, `cocycle_eq` and `comm` of the isomorphism.
