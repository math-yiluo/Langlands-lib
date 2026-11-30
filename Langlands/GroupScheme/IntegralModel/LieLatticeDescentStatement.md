# Descent of Lie lattices along a coefficient square: the statement

This file states `IntegralModel.LieLatticeDescentStatement`, the converse of the inclusion
`Lie(𝒢) ⊂ Lie(𝒢_A)` of `IntegralModel.LieLatticeCoefficientExtension`, under an intersection
hypothesis on the coefficient rings. It states the theorem and does not prove it.

## Setting

Lie algebras are the Library's dual-number kernels: for a group scheme `G` over `Spec K`,
`Lie(G) = ker(G(K[ε]) → G(K))` (`lieKernel G K`), and `GenericLie R G` is the type synonym of
`Additive (lieKernel G K)` carrying the `R`-module structure through `R → K`. For an integral
model `M : IntegralModel R K G` (an affine, flat group scheme `𝒢 = M.group` locally of finite
type over `Spec R`, with an isomorphism `M.genericIso` of its generic fibre with `G`),
`M.lieLattice` is the range of the injective `R`-linear map `M.lieMap : Lie(𝒢) → Lie(G)`
(`IntegralModel.LieLattice`).

For a domain `A` with fraction field `L` and a commuting square `R → A → L`, `R → K → L`,
`M.baseChange A L` is the base change of the model, an integral model over `A` of
`G_L = (GroupScheme.baseChange (Spec.algebraMap K L)).obj G` (`IntegralModel.BaseChange`), and
`GenericLie.baseChangeMap R A L G : Lie(G) → Lie(G_L)` is the base change map of Lie algebras
(the coefficient change `K[ε] → L[ε]` followed by the pullback comparison;
`IntegralModel.LieLatticeCoefficientExtension`).

## The statement

`LieLatticeDescentStatement` (universe `u`) says: for

- a domain `R` with fraction field `K` (`[IsDomain R] [Algebra R K] [IsFractionRing R K]`),
- a group scheme `G` over `Spec K` with `G.X.hom` affine, and `M : IntegralModel R K G`,
- a domain `A` with fraction field `L`, with `[Algebra R A] [Algebra K L] [Algebra R L]` and
  the scalar towers `R → A → L` and `R → K → L`,

if every `x ∈ K` whose image `algebraMap K L x` lies in the image of `algebraMap A L` lies in
the image of `algebraMap R K`, then every `Y : GenericLie R G` with
`GenericLie.baseChangeMap R A L G Y ∈ (M.baseChange A L).lieLattice` satisfies
`Y ∈ M.lieLattice`.

The converse of the hypothesis on `K` holds automatically by the commuting square, so the
hypothesis says that `K ∩ A = R` inside `L`. The converse of the conclusion is the Library's
`IntegralModel.baseChangeMap_mem_lieLattice`, which needs no hypothesis on `K`. Under the
hypothesis the statement therefore amounts to `Lie(𝒢) = Lie(G) ∩ Lie(𝒢_A)`, the intersection
taken in `Lie(G_L)` through `GenericLie.baseChangeMap`.

The statement places no hypothesis on the model beyond those of `IntegralModel`; in particular
the model need not be smooth.

For a nonarchimedean local field `F`, `L = inertiaFixedField F` its maximal unramified
extension inside a separable closure and `A = fixedFieldIntegers F` its ring of integers, with
the algebra structure `𝒪[F] → fixedFieldIntegers F` of `IntegralModel.UnramifiedModelDescent`,
the hypothesis on `K = F` is the Library's `unramifiedIntegerRange_intersection`, and
`M.baseChange A L` is `M.baseChangeUnramified`.

## Comparison with Kaletha–Prasad

Kaletha–Prasad §13.3.1 (printed p. 470; PDF p. 501) define `𝔤_{x,r}` as the Lie algebra of the
`𝔬`-group scheme `𝒢_{x,r}`, an `𝔬`-lattice in `𝔤(k)`. §13.3.3 (same page) lets `𝔤(K)_{x,r}` be the
`O`-lattice in `𝔤(K)` which is the Lie algebra of `(𝒢_{x,r})_O` and states
`𝔤_{x,r} = (𝔤(K)_{x,r})^Γ`; here `k` is the base field, `K` its maximal unramified extension,
`𝔬` and `O` their rings of integers and `Γ` the Galois group of `K/k`. Since `𝔤(k) = 𝔤(K)^Γ`,
this identity contains `Lie(𝒢) = 𝔤(k) ∩ Lie(𝒢_O)` inside `𝔤(K)` for `𝒢 = 𝒢_{x,r}`, which KP use
without a separate statement. `LieLatticeDescentStatement` is the inclusion
`𝔤(k) ∩ Lie(𝒢_O) ⊂ Lie(𝒢)` for an arbitrary integral model over an arbitrary coefficient square
with `K ∩ A = R`; with the forward inclusion it gives this equality for every model over
`𝒪[F]`. The identification `𝔤(k) = 𝔤(K)^Γ` is not part of the statement.

The corrections of 1 November 2024 have no entry for §13.3.

## Sources

- Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
  `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
  `05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`: §§13.3.1 and 13.3.3
  (printed p. 470; PDF p. 501).
- Kaletha–Prasad, *Corrections and additions*, 1 November 2024,
  `kaletha-prasad-2024-corrections`, SHA-256
  `23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.

## Provenance

Derived. KP's identity `𝔤_{x,r} = (𝔤(K)_{x,r})^Γ` contains the equality of the Lie algebra of
an `𝔬`-model with the intersection of `𝔤(k)` and the Lie algebra of its base change to `O`. The
statement isolates the nontrivial inclusion and replaces `𝔬 → O`, `k → K` by any commuting
square of domains and fraction fields with `K ∩ A = R`, the hypothesis under which the Library
proves the analogous statement for integral points, `integralPoints_eq_comap_baseChange`
(`IntegralModel.IntegralPointDescent`). It is written with the Library's
`GenericLie.baseChangeMap`, `IntegralModel.baseChange` and `IntegralModel.lieLattice`.

## Not claimed

- This file contains no proof of the statement.
- No statement about Galois-fixed vectors of `Lie(G_L)` is made.
- The image of `Lie(𝒢)` is not shown to span `Lie(𝒢_A)` over `A`.
