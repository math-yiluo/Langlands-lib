# Rigid inner twists of real groups and their strong real forms

This module proves the three parts of Kaletha's Theorem 5.2 (T. Kaletha, *Rigid inner forms of
real and p-adic groups*, Ann. of Math. 184 (2016), §5.2, pp. 595–596; source id
`kaletha-rigid-inner-forms-2016`) for a fixed section. The hypotheses on the section are the
following. Take `F` with `e : F ≃+* ℝ`, a separable closure `K`, complex conjugation
`c = ArchimedeanGalois.conj e`, and an extension `W` of `Γ` by `u`. Then `s` is a section of
`W → Γ` with `s(1) = 1`, and `y : u(K)` satisfies `W.incl y = s(c)²` with every coordinate
`RealU.coord e n y` a primitive `n`-th root of unity. The module
`Langlands.Endoscopy.Rigid.RealStrongSection` constructs such a section for a canonical
extension (`RealU.exists_generatingSection`). Kaletha uses his explicit realization of `W` and
the section `σ ↦ 1 ⊠ σ`. The proofs below use only these properties of `s`.

## An isomorphism from a conjugating element

Part (2) uses `RigidInnerTwist.exists_iso_of_cocycle_eq` from the module
`Langlands.Endoscopy.Rigid.InvariantBijectionProof`. Let `G` be connected reductive and `K`
algebraically closed and algebraic over `F`. If `b ∈ G(K)` satisfies `z₂(w) = b z₁(w) w(b)⁻¹`
for all `w ∈ W`, then that theorem gives an isomorphism `t₁ → t₂` of rigid inner twists with
element `b`.

## Part (1): `δ_z` is a strong real form

`RealStrong.cocycle_mul_smul`: for any cocycle `z` on `W`,
`z(s(c)) · c(z(s(c))) = z(s(c)²) = z(y)`. This is the cocycle identity together with
`W.proj (s c) = c`.

`RealStrong.isStrongRealForm_cocycle`: for a rigid inner twist realized by a central `z`, the
value `z(y)` is `φ(y)` for the algebraic homomorphism `φ : u → Z(K)` attached to the rigid
cocycle. So it lies in `pointSubgroup K z`, which is central (`pointSubgroup_le_center`). It has
finite order because `φ` factors through a finite level `LevelU i` (`finite_levelU`).

## Part (2): morphisms

`RealStrong.hom_eq_of_element_eq` (injectivity): two isomorphisms `f, f'` of rigid inner twists
with connected reductive targets and the same element agree. By the compatibility `f.comm` with
the inner twists `ψ₁, ψ₂`, the underlying morphisms agree on all `K`-points of the target of
`t₁` (every such point is `ψ₁(x)`). Since `K` is algebraically closed and `F` has characteristic
zero, `hom_ext_of_affinePoints` shows that the morphisms are equal.

`RealStrong.cocycle_ext`: two cocycles on `W` that agree on `u` and at `s(c)` agree everywhere.
Every `w` decomposes as `W.incl (ε w) · s(proj w)` (`UExtension.exists_decomposition`). The value
of a cocycle at `s(1) = 1` is `1`, and `proj w` is `1` or `c` (`eq_one_or_eq_conj`).

`RealStrong.exists_iso_of_strongRealForm` (surjectivity): let `G` be connected reductive and `z`
central. Suppose `x₂ = g x₁ c(g)⁻¹` for `xᵢ = zᵢ(s(c))`. Then `g` is the element of an
isomorphism `t₁ → t₂`. The restrictions `restrictCocycle W tᵢ.cocycle : u → G(K)` are algebraic
homomorphisms with central values. They agree at `y`: `x₂ c(x₂) = x₁ c(x₁)` because `x₁ c(x₁)`
is central (`RealStrong.conj_eq_of_comm`). Since `y` generates `u` topologically, they are equal
(`RealU.algebraicHom_ext`). Hence the cocycles `z₂` and `w ↦ g z₁(w) w(g)⁻¹` agree on `u`. They
also agree at `s(c)` by hypothesis, so `cocycle_ext` applies. Then
`RigidInnerTwist.exists_iso_of_cocycle_eq` gives the isomorphism.

## Part (3): the cocycle of a strong real form

`RealStrong.exists_rigidInnerTwist_of_mem`: let `G` be connected reductive, `z : Z → G` a central
monomorphism with `Z` affine, and `x` a strong real form whose square `x c(x)` lies in
`pointSubgroup K z`. Then there is a rigid inner twist `t` realized by `z` with connected
reductive target and `t.cocycle(s(c)) = x`. The proof goes as follows.

1. Let `n` be the order of the central element `x c(x)`. On the level `j = (K/F, n)` the image
   of `y` generates and has order `n` (`RealU.exists_eq_pow_of_level`,
   `RealU.orderOf_levelProj`). So `monoidHomOfForallMemZpowers` gives a homomorphism
   `LevelU j → G(K)` sending it to `x c(x)`. Composing with `levelProj j` gives an algebraic
   homomorphism `φ : u → G(K)`. Its values are powers of `x c(x)`, so they are central, lie in
   `pointSubgroup K z`, and are `Γ`-equivariant: `Γ` acts trivially on `u`
   (`RealU.smul_eq_self`), and `x c(x)` is `c`-fixed because it is central.
2. The factor set of `s` is `ξ(c, c) = y` and `ξ = 1` otherwise. The cochain `ζ(1) = 1`,
   `ζ(c) = x` satisfies `ζ(σ) σ(ζ(τ)) ζ(στ)⁻¹ = φ(ξ(σ, τ))`.
3. `UExtension.cocycle_of_decomposition` makes `w ↦ φ(ε w) · ζ(proj w)` a cocycle.
   `cocycle_of_decomposition_incl` shows that it restricts to `φ` on `u`. It is locally
   constant because `ε` and `levelProj j` are continuous and `Γ` is discrete. Thus the cocycle
   on `W` takes values in `G(K)`, and its restriction to `u` is the algebraic homomorphism `φ`
   with values in `pointSubgroup K z`. It is therefore a rigid cocycle.
4. `exists_rigidInnerTwist_of_cocycle` gives a rigid inner twist with this cocycle.
   `RigidInnerTwist.isConnectedReductive_target` shows that its target is connected reductive.
   At `s(c)` we have `ε(s(c)) = 1`, so the value is `ζ(c) = x`.
