# Torsion points fixed by the finite étale fundamental group come from sections

The module `Langlands.AbelianScheme.Tate.FixedTorsionRationalPoints` proves Galois descent
for torsion points of an abelian scheme `A` over a connected, locally Noetherian base `S`.
Let `s : Spec Ω ⟶ S` be a geometric point with `Ω` algebraically closed, and assume that
`s` is an epimorphism of schemes. Let `n > 0` be invertible on `S`. Then an `n`-torsion
point of `A` at `s` is fixed by the whole finite étale fundamental group at `s` (the
automorphism group of the fibre functor at `s`) exactly when it is the restriction of an
`S`-point.

The epimorphism hypothesis is used to show that the restricted `S`-point is itself
`n`-torsion. Without it the statement fails. For example, let `E` be the elliptic curve
`y² = x³ + x` over `ℝ`, take `S = E` and the constant abelian scheme `E ×_ℝ S`, and let `s`
be the complex point `(i, 0)` of `S`. The diagonal section restricts to a `2`-torsion point
at `s`. The component of the `2`-torsion cover through it is `E ×_ℝ Spec ℂ`, a connected
cover of degree two, and its monodromy exchanges `(i, 0)` and `(-i, 0)`. So this torsion
point is the restriction of an `S`-point but is not fixed.

## Contents

- `basePoint s : Over.mk s ⟶ Over.mk (𝟙 S)` is the unique map to the terminal object of
  the slice (`eq_basePoint`).
- `pointRestriction s G : (Over.mk (𝟙 S) ⟶ G.X) →* (Over.mk s ⟶ G.X)` precomposes with
  `basePoint s`. `pointRestriction_injective` holds when `s` is an epimorphism of schemes.
- `levelMonodromy_fixed_iff` assumes `[ConnectedSpace S] [IsLocallyNoetherian S]
  [IsAlgClosed Ω] [Epi s]`, `0 < n` and `n` invertible on `S`. Under these assumptions, an
  `n`-torsion point `y` of `A` at `s` satisfies `levelMonodromy … n … g y = y` for all `g`
  exactly when `y = pointRestriction s A.toGrp x` for some `S`-point `x`.

## Proof

The torsion `y` corresponds to a point `k` of the kernel of multiplication by `n`, through
`GroupScheme.Tate.kernelLevelEquiv`. This kernel is the finite étale cover
`torsionCover htor A n hn hu`. By `kernelPoint_levelMonodromy`, the action of `g` on `y`
is the action of `g` on the fibre point `k`.

- If `y` is fixed, then `k` is a fixed fibre point. `sectionOfFixedGeometricLift`
  (`Langlands.AlgebraicGeometry.FiniteEtale.FixedPointSection`) gives a section `σ` of the
  cover through `k`. Its composite with the kernel inclusion is an `S`-point restricting
  to `y`.
- If `y` is the restriction of `x`, then `x^n = 1` by injectivity of restriction. So `x`
  factors through the kernel, as `x'`, and `k = basePoint s ≫ x'`. View `x'` as a morphism
  of covers from the trivial cover `𝟙 S`. The action is natural (`smul_naturality`), and
  it fixes the unique fibre point `basePoint s` of the trivial cover. So `g` fixes `k`,
  hence `y`.

## Provenance

This is internal infrastructure. It is the Galois-descent step in the proof of the relation
(2.2.5.1) of SGA 7 I, Exposé IX. There, `K̃` is the maximal unramified extension of `K`
inside `K̄`, so the inertia group is `Gal(K̄/K̃)`, and the invariants `(ₘA(K̄))^I` are
identified with `ₘA(K̃)`. Here the same step is stated for the finite étale fundamental
group used by `rationalMonodromyRepresentation`. Source: transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`, proof of Proposition 2.2.5.
