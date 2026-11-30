# Descent of Lie lattices along a coefficient square

This module proves the statement `IntegralModel.LieLatticeDescentStatement` (module
`IntegralModel.LieLatticeDescentStatement`) as `IntegralModel.lieLatticeDescent`, together with
the named theorems below and the instance for the maximal unramified extension of a
nonarchimedean local field.

## Setting

Lie algebras are the Library's dual-number kernels: for a group scheme `G` over `Spec K`,
`Lie(G) = ker(G(K[ε]) → G(K))` (`lieKernel G K`), and `GenericLie R G` is
`Additive (lieKernel G K)` with the `R`-module structure through `R → K`. For an integral model
`M : IntegralModel R K G`, `M.lieLattice` is the image of the injective map
`M.lieMap : Lie(𝒢) → Lie(G)` (`IntegralModel.LieLattice`).

The module `IntegralModel.LieLatticeCoefficientExtension` defines the base change map
`GenericLie.baseChangeMap R A L G : Lie(G) → Lie(G_L)` for a commuting square of domains and
fraction fields `R → A → L`, `R → K → L`, and proves `baseChangeMap_mem_lieLattice`: the map
carries `Lie(𝒢)` into the Lie lattice of the base-changed model `M.baseChange A L`. This module
proves the converse under the hypothesis that every `x ∈ K` whose image in `L` lies in the image
of `A` lies in the image of `R` (that is, `K ∩ A = R` inside `L`). Then
`Lie(𝒢) = Lie(G) ∩ Lie(𝒢_A)` inside `Lie(G_L)`. Over a nonarchimedean local field `F` with
maximal unramified extension `K` this is `𝔤(F) ∩ Lie(𝒢_{𝒪_K}) = Lie(𝒢)`.

## Descent of points (`Lie.exists_affineMap_eq_of_affineMap_eq`)

Let `G` be a group scheme over `Spec R` with `G.X.hom` affine, and let `A, B, C, D` be
`R`-algebras. Let `f : A → B` be injective and `g : B → D`, `h : C → D` algebra maps such that
every `b ∈ B` with `g b ∈ range h` lies in `range f`. If a `B`-point `x` and a `C`-point `w` of
`G` have the same image in `G(D)` (`Lie.affineMap`), then `x = f_*(x')` for an `A`-point `x'`.

The proof writes `G.X` as `algSpec E` for an `R`-algebra `E` (`essImage_algSpec`, since `G.X` is
affine), so that points are algebra maps out of `E`. The algebra map `E → B` of `x` takes values
in `range f` by the hypothesis, and its corestriction composed with `f⁻¹ : range f → A` is the
algebra map of `x'`.

## Lie lattices (`IntegralModel`)

Let `R` be a domain with fraction field `K`, `G` an affine group over `K` and
`M : IntegralModel R K G`.

- `mem_lieLattice_iff_exists_lieKernelMap`: `Y ∈ M.lieLattice` if and only if the
  `K[ε]`-point of `𝒢` attached to `Y` (`M.genericLieEquiv.symm Y`) is the image of an element
  of `lieKernel M.group R`, i.e. of an `R[ε]`-point of `𝒢` with trivial reduction.
- `genericLieEquiv_symm_val`: the `K[ε]`-point of `𝒢` attached to `Y` is the point of `G`
  attached to `Y`, transported through `M.genericIso` and the comparison
  `Lie.affineBaseChangeEquiv`; it holds by `rfl`.
- `coefficientAlgMap_ofId_injective`: the coefficient change `R[ε] → K[ε]` is injective (only
  the injectivity of `R → K` is used).

Now let `A` be a domain with fraction field `L` such that the square `R → A → L`,
`R → K → L` commutes, and let `M.baseChange A L` be the base-changed model over `A` of `G_L`
(`IntegralModel.BaseChange`).

- `affineMap_genericLieEquiv_symm_eq`: if `W ∈ Lie(𝒢_A)` and `Y ∈ Lie(G)` have the same image
  in `Lie(G_L)`, then the `K[ε]`-point of `𝒢` attached to `Y` and the `A[ε]`-point of `𝒢`
  attached to `W` have the same image in `𝒢(L[ε])`. The proof unfolds
  `GenericLie.baseChangeMap` and uses `affineBaseChangeEquiv_baseChangeGenericIso` and
  `Lie.affineBaseChangeEquiv_naturality`, as the Library's `lieMap_baseChangeMap` does.
- `mem_lieLattice_of_baseChangeMap_mem`: assume the intersection hypothesis
  `∀ x : K, algebraMap K L x ∈ Set.range (algebraMap A L) → x ∈ Set.range (algebraMap R K)`.
  If `GenericLie.baseChangeMap R A L G Y` lies in `(M.baseChange A L).lieLattice`, then
  `Y ∈ M.lieLattice`. The hypothesis passes to the dual numbers componentwise
  (`K[ε] ∩ A[ε] = R[ε]` inside `L[ε]`), so the descent of points above gives an `R[ε]`-point
  `x'` of `𝒢` whose image in `𝒢(K[ε])` is the point attached to `Y`. The reduction of `x'` is
  trivial: its image in `𝒢(K)` is the reduction of the point attached to `Y`, which is trivial,
  and `𝒢(R) → 𝒢(K)` is injective (`Lie.affineMap_jointly_injective`). Then
  `mem_lieLattice_iff_exists_lieKernelMap` concludes.
- `baseChangeMap_mem_lieLattice_iff`: under the same hypothesis,
  `GenericLie.baseChangeMap R A L G Y ∈ (M.baseChange A L).lieLattice ↔ Y ∈ M.lieLattice`,
  combining the previous theorem with `baseChangeMap_mem_lieLattice`.
- `lieLattice_eq_comap_baseChangeMap`: under the same hypothesis, the additive subgroup
  `M.lieLattice` equals the inverse image of `(M.baseChange A L).lieLattice` under
  `GenericLie.baseChangeMap R A L G`.

## The statement (`IntegralModel.lieLatticeDescent`)

`IntegralModel.lieLatticeDescent : IntegralModel.LieLatticeDescentStatement.{u}` introduces the
data of the statement and applies `mem_lieLattice_of_baseChangeMap_mem`. The hypothesis of the
statement is the implication above; its converse holds automatically by the commuting square.

## Unramified instance

`baseChangeMap_mem_lieLattice_baseChangeUnramified_iff`: for a nonarchimedean local field `F`,
`inertiaFixedField F` its maximal unramified extension inside a separable closure,
`fixedFieldIntegers F` the ring of integers of that field and `M : IntegralModel 𝒪[F] F G`,
`Y ∈ Lie(G)` lies in `M.lieLattice` if and only if its base change lies in the Lie lattice of
`M.baseChangeUnramified`. The intersection hypothesis is the forward implication of the
Library's `unramifiedIntegerRange_intersection`. The algebra structure
`𝒪[F] → fixedFieldIntegers F` and its scalar tower are the ones used to define
`M.baseChangeUnramified` in `IntegralModel.UnramifiedModelDescent`; the module redeclares them as
private local instances.

No hypothesis on the model beyond those of `IntegralModel` is assumed; in particular the model
need not be smooth. The same
intersection hypothesis gives the corresponding statement for integral points,
`integralPoints_eq_comap_baseChange` (`IntegralModel.IntegralPointDescent`).

## Comparison with Kaletha–Prasad

Kaletha–Prasad §13.3.1 (printed p. 470; PDF p. 501) define `𝔤_{x,r}` as the Lie algebra of the
`𝔬`-group scheme `𝒢_{x,r}`. §13.3.3 (same page) lets `𝔤(K)_{x,r}` be the Lie algebra of
`(𝒢_{x,r})_O` and states `𝔤_{x,r} = (𝔤(K)_{x,r})^Γ`; here `k` is the base field, `K` its
maximal unramified extension, `𝔬` and `O` their rings of integers and `Γ` the Galois group of
`K/k`. Since `𝔤(k) = 𝔤(K)^Γ`, this identity contains `Lie(𝒢) = 𝔤(k) ∩ Lie(𝒢_O)` inside
`𝔤(K)` for `𝒢 = 𝒢_{x,r}`, which KP use without a separate statement;
`baseChangeMap_mem_lieLattice_baseChangeUnramified_iff` is this equality for any model over
`𝒪[F]`. The identification `𝔤(k) = 𝔤(K)^Γ` is not part of this module.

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

Derived. For the commuting coefficient square, descent of point coordinates uses the equality
`A ∩ K = R` inside `L`, where the rings are identified with their images; this descent is
standard. The Lean proof uses Mathlib's description of affine
schemes over `R` by the functor `algSpec` (`essImage_algSpec`, `algSpec.fullyFaithful`), and from
the Library `Lie.affineMap` (`GroupScheme.AffinePoints`), `Lie.reduction`
(`Lie.DualNumberKernel`), `Lie.affineMap_jointly_injective` (`Lie.AffineModule`),
`Lie.affineBaseChangeEquiv` (`Lie.BaseChange`), `IntegralModel.lieMap` and
`IntegralModel.genericLieEquiv` (`IntegralModel.LieLattice`) and the base change lemmas of
`IntegralModel.LieLatticeCoefficientExtension`. No external code is adapted.

## Not claimed

- No statement about Galois-fixed vectors of `Lie(G_L)` is made.
- The image of `Lie(𝒢)` is not shown to span `Lie(𝒢_A)` over `A`.
