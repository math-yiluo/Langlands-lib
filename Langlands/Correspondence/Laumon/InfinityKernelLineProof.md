# Proof that the Fourier kernels at `∞` are character lines of Swan conductor one

This module proves the statement `InfinityKernelLineStatement` of
`Langlands.Correspondence.Laumon.InfinityMonodromyProperties` as the theorem
`Langlands.Henniart.Laumon.infinityKernelLine : InfinityKernelLineStatement.{u}`.

For a finite field `k` with `q` elements, a prime `ℓ` different from the characteristic of `k` and
a nontrivial additive character `ψ : k → ℚ̄_ℓ`, the family of characters is
`a ↦ artinSchreierCharacter k k ψ a` of `Gal(k((t))^sep/k((t)))`, `t = 1/x`: the character
`τ ↦ ψ(−a_τ)`, where `τ u = u + a_τ` for a root `u` of `u^q − u = a/t`
(module `Langlands.Correspondence.Laumon.ArtinSchreierCharacter`). This follows Laumon (1987),
Exemple (2.1.2.8) and the proof of Proposition (2.3.1.1): at `∞`, for every `a ∈ k`, `Lψ(a x)` is
the Artin–Schreier line of `u^q − u = a/t`. For `a ≠ 0` the function `a x = a/t` has a pole of
order one, which gives the Swan conductor `1`; for `a = 0` it is zero and the character is
trivial. Laumon applies the slope-one example to the difference of two distinct parameters; in
the statement this is the character `χ a · (χ b)⁻¹ = χ (a − b)` with `a − b ≠ 0`.

## Declarations

- `nonempty_equiv_ladicCharacterLine_of_finrank_eq_one`: a finite representation `A` of a group
  `H` over `ℚ̄_ℓ` of dimension `1` on which every `h` acts as multiplication by `χ h`, for a
  character `χ : H →* ℚ̄_ℓˣ`, is equivalent (`FiniteRepresentation.Equiv`) to
  `ladicCharacterLine χ`. Proof: any linear isomorphism `A ≃ ℚ̄_ℓ`
  (`LinearEquiv.ofFinrankEq`) intertwines, since both actions are multiplication by `χ h`.
- `infinityKernelLine`: the statement, with `χ a = artinSchreierCharacter k k ψ a`.
  - Additivity `χ (a + b) = χ a * χ b`: `artinSchreierCharacter_mul_inv` gives
    `χ (a + b) · (χ b)⁻¹ = χ a`.
  - The local monodromy `infinityMonodromy k ℓ (fourierFibreKernel k ℓ ψ a) 0` is a line on which
    `τ` acts by `χ a τ` (`infinityMonodromy_fourierFibreKernel`, module
    `Langlands.Correspondence.Laumon.InfinityKernelMonodromy`), hence equivalent to
    `ladicCharacterLine (χ a)` by the previous lemma.
  - Swan conductor: for `a ≠ 0` and `ψ ≠ 1`,
    `ladicSwan (MonoidHom.id _) (ladicCharacterLine (χ a)) = 1` is
    `slopeSupport_ladicSwan_artinSchreierCharacter` (module
    `Langlands.Correspondence.Laumon.ArtinSchreierBreakProof`).

The statement uses the valuation on `LaurentSeries k` given by
`Langlands.LocalField.Laurent.valuativeRel`; this module declares the same local instance, and
removes the global weil-conjectures instances `CategoryTheory.sfbRegularAbMonoidal` and
`WeilConjectures.CompletedCoefficientPushforward.hasDerived`, as the statement module does.

## The route through the Library

The local monodromy is computed in four steps, each in its own module:

1. `Langlands.Correspondence.Laumon.CondensedArtinSchreierStalk`,
   `Langlands.Correspondence.Laumon.CondensedArtinSchreierGalois` and
   `Langlands.Correspondence.Laumon.CondensedArtinSchreierTrace`: on the condensed model, the
   stalk of a pullback of the Artin–Schreier sheaf `L_ψ` at a point with a chosen root of
   `u^q − u = y` is described through that root, and an automorphism of the point that moves
   the root by `c ∈ k` acts on it by `ψ(−c)`; over a separably closed point this is a trace
   identity.
2. `Langlands.Correspondence.Laumon.FieldMonodromyArtinSchreier`: through the weil-conjectures
   comparison of the Galois action on global sections with its condensed model, the field
   monodromy of a lisse sheaf whose condensed model is a pullback of `L_ψ` is a line with these
   eigenvalues.
3. `Langlands.Correspondence.Laumon.InfinityKernelPoint`: on the punctured end trait at `∞`, the
   pullback of `Lψ(a x)` is the pullback of `L_ψ` along the point `a/t`, and `u^q − u = a/t` has
   a root moved by `τ` by `a_τ`.
4. `Langlands.Correspondence.Laumon.InfinityKernelMonodromy`: combining the two gives the action
   of `τ` by `ψ(−a_τ)` on the local monodromy at `∞`.

## Sources

- G. Laumon, *Transformation de Fourier, constantes d'équations fonctionnelles et conjecture
  de Weil*, Publ. Math. IHÉS 65 (1987), `laumon-1987-fourier-weil`, Exemple (2.1.2.8), p. 154,
  and the proof of Proposition (2.3.1.1), pp. 158–159.
