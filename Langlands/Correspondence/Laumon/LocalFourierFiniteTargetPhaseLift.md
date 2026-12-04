# The phase at infinity of the transform at a finite point, as a lisse lift

Module `Langlands.Correspondence.Laumon.LocalFourierFiniteTargetPhaseLift`, namespace
`Langlands.Henniart.Laumon`.

This module states Laumon's description of the vanishing cycles at the origin of the dual line
of the Fourier transform of a perverse complex. It is phrased as a lisse lift of the local
Fourier transform `F^(∞,0')`, natural in the input: `LocalFourierFiniteTargetPhaseLiftStatement`.
The module states the comparison and does not prove it.

## Source

Laumon (1987), (2.3.2), printed pp. 159–160. Let `K` be a perverse sheaf on the affine line `A`
and `K' = 𝓕ψ(K)` its Fourier transform on the dual line `A'`, again perverse. For a finite point
`s'` of `A'`, the specialization triangle `sp^*(K'|s') ⟶ K'|η_{s'} ⟶ RΦ_{s'}(K') ⟶` (SGA 7 XIII
(1.4.2.2)) gives the exact sequence
`0 ⟶ 𝓗⁻¹(K')_{s'} ⟶ (K')^{-1}_{η_{s'}} ⟶ R⁻¹Φ_{s'}(K') ⟶ 𝓗⁰(K')_{s'} ⟶ 0` of
`G_{s'}`-modules, and the other terms vanish. Proposition (2.3.2.1) (iii), printed p. 160, gives,
functorially in `K`, an isomorphism of `G_{s'}`-modules between `R⁻¹Φ_{s'}(K')` and the stalk at
the point `(∞, s')` of the vanishing cycles, for the projection to `A'`, of the global kernel on
`D × A'` built from `pr^*(a_!K)` and `L_ψ(x x')` (`a : A → D` the compactification). Only the
point at infinity of the source line contributes: by (2.3.2.1) (i) these vanishing cycles vanish
on `A × s'`, since the kernel is lisse on `A × A'`. Lemme (2.4.2.1) (ii),
printed p. 162, identifies that stalk at `s' = 0'` with the local Fourier transform
`F^(∞,0')(V)`, given an isomorphism of perverse sheaves `π^*K ≅ V[1]` on the generic point of
the trait at infinity (`π : T → D`, `π ↦ 1/x`, and `π' ↦ x'` on the target trait at `0'`).

Two remarks give the form stated here.

- A perverse complex on a curve has `𝓗⁻¹` without punctual sections, `𝓗⁰` punctual and no other
  cohomology sheaves. Its restriction to the punctured trait `η_∞` at infinity is therefore
  `𝓗⁻¹(K)|η_∞` placed in degree `-1`, and one can take `V = 𝓗⁻¹(K)|η_∞`.
- If the stalk of `K'` at `0'` vanishes, the exact sequence above identifies `R⁻¹Φ_{0'}(K')` with
  the generic stalk `𝓗⁻¹(K')|η_{0'}`.

Together:

`𝓗⁻¹(𝓕ψ(K))|η_{0'} ≅ F^(∞,0')(𝓗⁻¹(K)|η_∞)` when `𝓕ψ(K)` has zero stalk at `0'`.

Laumon uses this in (2.5.6), printed p. 169, first display, for the transform `K = 𝓕ψ(j_!F[1])`
of `j_!F[1]`, where `j : 𝔾_m → A` is the inclusion and `F` is lisse on `𝔾_m` and tame at `∞`. There
`𝓕ψ(K) ≅ a^*(j_!F[1])(-1)` by the inversion formula (Théorème (1.2.2.1), printed p. 141, and
Corollaire (1.2.2.3), printed p. 143), so its stalk at the origin is zero.

## The statement

`LocalFourierFiniteTargetPhaseLiftStatement` quantifies over finite fields `k`, primes
`ℓ ≠ char k`, nontrivial additive characters `ψ : k → Q̄ℓ`, compatible systems
`S : LocalFourierSystem k`, categories `C` (universes `v`, `w`) and functors
`K : C ⥤ Dᵇc(A)` to bounded constructible complexes on `fourierLine k`.

Its hypotheses, for every object `X` of `C`, are:

1. the Weil realization of `K X` is perverse (`WeilComplex.IsCurvePerverse`);
2. the stalk of the transform at the origin vanishes: the derived pullback of
   `boundedConstructibleArithmeticFourier k ℓ ψ (K X)` along the origin `fourierOrigin k`
   (`boundedConstructibleUpperStar`) is zero.

Its conclusion is `IsLocalFourierLisseLift ℓ ψ .infinityZero S I F` for the input functor
`I = K ⋙ lineEndCohomologyFunctor k ℓ .dualInfinity (-1)` (`X ↦ 𝓗⁻¹(K X)|η_∞`) and the functor
`F = K ⋙ boundedConstructibleArithmeticFourier k ℓ ψ ⋙ lineEndCohomologyFunctor k ℓ .zero (-1)`
(`X ↦ 𝓗⁻¹(𝓕ψ(K X))|η₀`). The arithmetic monodromy of `F X` is identified with the Fourier stalk
of `I X` for the phase `.infinityZero` (Laumon's `F^(∞,0')`), compatibly with the Galois actions
and naturally in `X`.

The Library has one line, `fourierLine k`, for both the source and the target of the transform.
The source end `∞` is the end `.dualInfinity`, as in the inputs of
`LocalFourierInfinityZeroGlobalStatement` (module `LocalFourierLeftCompositionReduction`). The
target point `0'` is the origin, with punctured trait the end `.zero`.
`boundedConstructibleArithmeticFourier k ℓ ψ` is Laumon's
`𝓕ψ(K) = Rpr'_!(pr^*K ⊗ Lψ(xx'))[1]`, which carries the shift `[1]`. For a perverse `K` its
transform is perverse, and its generic parts at infinity and at the origin are in degree `-1`.

The source category `C` is arbitrary, so the statement applies to any family of perverse inputs
whose transforms vanish at the origin. For `K = F ↦ 𝓕ψ(j_!F[1])` on lisse sheaves on `𝔾_m` tame at
`∞`, it gives `LocalFourierInfinityZeroGlobalStatement` after the degree shifts
`𝓗⁻¹(𝓕ψ(j_!F[1])) = 𝓗⁰(𝓕ψ(j_!F))`.
