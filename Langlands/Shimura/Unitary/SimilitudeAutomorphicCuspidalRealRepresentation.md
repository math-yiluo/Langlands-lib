# The twisted real action on the closure of a cuspidal module

Let `D` be division algebra data with Harris signature charts `C`. Write `𝒜₁` for
the forms of trivial positive real character, `Φ₁` for `D.cuspidalL2Map`, and `W`
for an irreducible admissible archimedean module in `𝒜₁` lying over an irreducible
summand of the cuspidal spectrum. Let `P` be the closure of `Φ₁(W)` in `L²([GG])`.
Use `K_max` for `harrisRealMaximalCompact D C`, `K_∞` for the Harris
archimedean centralizer, and `K_c` for the intersection of `K_∞` with the kernel
of the multiplier.

The module `SimilitudeAutomorphicCuspidalClosure` proves that `P` is invariant
and topologically irreducible under right translation. The definition
`D.cuspidalClosureAction` restricts right translation to `P`.
The definition `D.cuspidalRealAction` pulls this action back to `GG(ℝ)` through
`D.infiniteAdelicPointsContinuousEquiv` and multiplies the action of `g` by
`D.multiplierCpowReal s g`. This character is the real restriction of
`D.multiplierCpowOnPoints s` from `MultiplierCpowTwist`.
Continuity follows from that of the two factors, and twisting preserves the
closed invariant subspaces because the character takes invertible values.
The twist is trivial where the real multiplier has square `1`, so the action
there preserves the inner product. The center acts by scalars on the untwisted
action by Schur's lemma for irreducible unitary representations. Multiplying
these scalars by the twisting character gives `exists_centralCharacter_cuspidalRealAction`.

The finite part is computed in `isFiniteVector_cuspidalRealAction_iff`.
Finiteness for the twisted `K_∞` action gives finiteness for the untwisted
`K_c` action. A finite coset cover gives finiteness for `K_max`, so closure
recovery for the compact group of the cuspidal decomposition puts the vector in
`Φ₁(W)`. Conversely, on `𝒜₁` every element of `K_∞` acts through a compact
factor because the positive real scalar factor fixes the form. After applying
`Φ₁`, the twisted orbit lies in the finite-dimensional span of the compact
orbit. For admissibility, intertwiners from finite-dimensional `K_max`-modules
land in `Φ₁(W)`, where admissibility bounds their dimension. The finite coset
cover and the fact that positive real scalars act through a character give
admissibility for `K_∞`.

The definition `D.cuspidalFiniteMap` sends `φ ∈ W` to `Φ₁ φ` in the finite part.
The finite-part calculation and the injectivity of `Φ₁` make this map bijective.
Using `D.cuspidalTwistMap`, multiplication by the adelic multiplier character,
the equivalence `D.cuspidalFiniteEquiv` identifies the finite part with the
twisted copy of `W` in the full space of forms. The compact action corresponds
under this equivalence, and the twisted copy is stable under the compact and
Lie algebra actions on forms by the twist identities in `MultiplierCpowTwist`.
