# Special-fibre kernels of minimal congruent torus models

The module `Langlands.Geometry.Building.TorusFiltration.KernelImageProof`
proves `MinimalCongruentKernelImageStatement` (Kaletha–Prasad Proposition
B.10.15) as the theorem `minimalCongruentKernelImage`. The Lie lattice
shift of Lemma A.5.13(4) enters through the theorem
`IntegralModel.congruenceModelLieLattice`.

Let `F` be a nonarchimedean local field, `K = inertiaFixedField F` its
maximal unramified extension, `O = fixedFieldIntegers F` and `κ` the residue
field of `O`. Let `T` be a torus over `K`. For depths `0 ≤ r < s` put
`t = max s (r + 1)`. Write `𝒯_a` for the minimal congruent model at depth
`a` and `𝒯̄_a` for its special fibre. Let `f : 𝒯̄_s → 𝒯̄_r` and
`g : 𝒯̄_t → 𝒯̄_s` be the special-fibre maps of the comparison homomorphisms
`minimalCongruentModelHom`. The theorem says that the full kernel `J` of `f`
is smooth, connected and unipotent. Its inclusion `kernelι f` is a closed
immersion. Also `g = q ≫ kernelι f` for an fppf quotient `q : 𝒯̄_t → J`
whose kernel functor equals that of `g`.

## A general kernel lemma

The private theorem `specialFibreKernel_of_intersection` works over a
Henselian local domain `R` with fraction field `K` and an algebraically
closed residue field `κ`. It takes three smooth integral models `M`, `N`,
`P` of an affine group `G` over `K`. It also takes model homomorphisms
`φ : N → M` and `ψ : P → N`, both over the identity of `G`. Put
`f = φ.specialFibreMap` and `g = ψ.specialFibreMap`. The lemma assumes:

- the integral points of `P` are those of `N` that lie in the first
  congruence subgroup `M.congruenceSubgroup`;
- `N.lieLattice ⊓ (𝔪 • M.lieLattice) ≤ P.lieLattice`, where `𝔪` is the
  maximal ideal of `R`;
- the special fibre of `P` is connected and unipotent.

It concludes all clauses of the statement for `f`, `g` and `P`. The steps
are as follows.

1. **Closed immersion.** `kernelι_isClosedImmersion f` shows that the
   kernel inclusion `i = kernelι f` is a closed subgroup. So `J` is affine
   and locally of finite type over `κ`.
2. **Vanishing of `g ≫ f`.** Let `z` be a residue point of the special fibre of `P`.
   `IntegralModel.reduction_surjective` lifts `z` to an integral section
   `x`, by Henselian lifting for the smooth model `P`. The generic point of
   `x` lies in `M.congruenceSubgroup` by the first hypothesis. So
   `mem_congruenceSubgroup` gives an integral section `y` of `M` with
   trivial reduction and the same generic point.
   `integralPointMap_injective` identifies `y` with the image of `x` in `M`.
   `Hom.reduction_naturality` for `φ` and `ψ` then shows that `z` maps to
   `1` under `g ≫ f`. The special fibre of `P` is smooth, hence reduced, and
   is locally of finite type. So `hom_ext_rationalPoints` upgrades this
   identity on `κ`-points to `g ≫ f = 0` as morphisms of group schemes.
3. **The factorization.** The kernel is a pullback, so `g ≫ f = 0` gives
   `q : P.specialFibre → J` with `q ≫ i = g`.
4. **Surjectivity on residue points.** Let `z` be a `κ`-point of `J`. Lift
   `i z` to an integral section `x` of `N` by Henselian lifting. Naturality
   for `φ` shows that the image of `x` in `M` reduces to `1`. So the generic
   point of `x` lies in `M.congruenceSubgroup`. By the first hypothesis it
   then comes from an integral section `y` of `P`. Injectivity of
   `integralPointMap` gives `ψ y = x`. Naturality for `ψ` shows that the
   reduction of `y` maps to `z` under `q`, which can be checked after
   composing with the monomorphism `i`.
5. **Surjectivity of the differential.** The Lie algebras are computed on
   dual-number points (`GenericLie`, `Lie.targetMapLinear`). Let `Z` be a
   tangent vector of `J`. `lieReduction_surjective` for the smooth model `N`
   gives an integral Lie vector `X` of `N` reducing to the tangent vector
   `i Z`. Its image `V` in `M` reduces to `0`, because `i Z` lies in the
   kernel of `f` on dual-number points. `ker_lieReduction` identifies the
   kernel of reduction for the smooth model `M` with
   `𝔪 • Lie(M)`. Hence the generic Lie vector of `X` lies in
   `N.lieLattice ⊓ (𝔪 • M.lieLattice)`. By the second hypothesis it lies in
   `P.lieLattice`, so it comes from an integral Lie vector `Y` of `P`. The
   reduction of `Y` maps to `Z` under `q`. This holds because `i` is
   injective on tangent vectors (`Lie.targetMapLinear_injective`), so the
   identity can be checked after applying `i`.
6. **Smoothness of `q` and the fppf quotient.**
   `Lie.smooth_of_surjective_differential` makes `q` smooth, since its
   source is smooth and its differential is surjective. Step 4 and
   `SemisimpleCentralizer.surjective_of_rational_lifts` make `q` surjective.
   So `q` is flat, surjective and locally of finite presentation.
   `i` is a monomorphism, so `range_kernelι_comp_mono` gives equal kernel
   functors for `q` and `q ≫ i = g`. Thus `q` is an fppf quotient with
   kernel that of `g`.
7. **Properties of `J`.** `IsFppfQuotient.smooth_target` gives smoothness
   of `J` from the smooth source. `J` is connected as the image of the
   connected special fibre of `P` under the surjection `q`.
   `IsUnipotent.of_flat_surjective` gives unipotence of `J` from that of
   the special fibre of `P`.

## Specialization to minimal congruent models

`minimalCongruentKernelImage` applies the lemma with `R = O`,
`M = 𝒯_r`, `N = 𝒯_s` and `P = 𝒯_t`. The two comparison homomorphisms are
`minimalCongruentModelHom` for `r ≤ s` and `s ≤ t`. The ring `O` is a
Henselian discrete valuation ring by `fixedFieldIntegers_strictHenselian`.
Its residue field is algebraically closed by
`fixedFieldResidueIsAlgClosure`. The hypotheses are checked as follows.

- **Points.** `minimalCongruentCongruence` identifies the first congruence
  subgroup of `𝒯_r` with `T(K)_{r+1}`. The integral points of `𝒯_a` are
  `T(K)_a`. By `minimalCongruentPoints_antitone` the intersection
  `T(K)_s ∩ T(K)_{r+1}` is `T(K)_{r+1}` when `s ≤ r + 1` and `T(K)_s`
  when `r + 1 ≤ s`. In both cases it is `T(K)_t`.
- **Lie lattices.** `smul_lieLattice_eq_minimalCongruentLie` with `k = 1`,
  fed with `IntegralModel.congruenceModelLieLattice`, gives
  `𝔪 • Lie(𝒯_r) = t(K)_{r+1}`. This is Lemma A.5.13(4) of Kaletha–Prasad.
  The Lie lattice of `𝒯_a` is `t(K)_a` by definition of
  `minimalCongruentLie`. The same case split shows that
  `t(K)_s ⊓ t(K)_{r+1}` is contained in `t(K)_t`.
- **Connectedness.** `minimalCongruentModel` provides geometrically
  connected fibres. `hasGeometricallyConnectedSpecialFibre_of_geometricallyConnected`
  and `hasConnectedSpecialFibre_of_geometricallyConnected` give
  connectedness of `𝒯̄_t`.
- **Unipotence.** `t ≥ r + 1 > 0`, so `minimalCongruentPositiveUnipotent`
  shows that `𝒯̄_t` is unipotent.

The cases `r = 0` and `t = s` need no separate treatment.

## Comparison with the source

Kaletha–Prasad compare residue points to identify the image of
`𝒯̄_t → 𝒯̄_s` with the reduced kernel. They use the lifting of Lemma 8.1.3
and the congruence property of Proposition B.10.10. Steps 2 and 4 follow this
comparison. For smoothness, Kaletha–Prasad bound the kernel dimensions of
`𝒯̄_{r+1} → 𝒯̄_s` and `𝒯̄_s → 𝒯̄_r` by the cokernels of their
differentials. These cokernels are `t(K)_s/t(K)_{r+1}` and `t(K)_r/t(K)_s`
by Lemma A.5.13(4), and the dimension count forces equality. The Lean proof
counts no dimensions. It uses Lemma A.5.13(4) to lift tangent vectors through
`q` (step 5). A surjective differential then makes `q` smooth, and the
kernel is smooth as the target of an fppf quotient of a smooth group.

## Sources

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Proposition B.10.15, printed pp. 693–694 (PDF pp. 724–725), with
Corollary 2.10.10, Lemma 8.1.3, Proposition B.10.10 and Lemma A.5.13(4).
The corrections of 1 November 2024, PDF p. 50, amend Definition B.10.8 and
add the separately numbered Remark B.10.15 on Galois stability and descent.
