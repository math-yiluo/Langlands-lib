# Abelian quotients detected by a Tate-injective map to a split semiabelian group: proof

The module `Langlands.AbelianScheme.TateInjectiveSemiabelianKernelProof` proves the
proposition `Langlands.AbelianScheme.TateInjectiveSemiabelianKernelStatement` (module
`Langlands.AbelianScheme.TateInjectiveSemiabelianKernelStatement`, imported unchanged). The
exact-target theorem is `Langlands.AbelianScheme.tateInjectiveSemiabelianKernel`, with the
statement's universe parameter `u`. The helper results live in the namespace
`Langlands.AbelianScheme.TateInjectiveSemiabelianKernel`.

## Statement proved

Let `k` be an algebraically closed field and `ℓ` a prime with `(ℓ : k) ≠ 0`. Let `G` be a
commutative group scheme over `Spec k` that is smooth, quasi-compact and connected, let `G'`
be a commutative group scheme over `Spec k` with a split semiabelian presentation `P'`
(`SplitSemiabelianPresentation`: a smooth surjective homomorphism `P'.quotientMap` onto an
abelian variety `P'.quotient`, with an isomorphism `P'.torusIso` from a split torus to its
scheme-theoretic kernel), and let `ψ : G ⟶ G'` be a homomorphism whose rational `ℓ`-adic Tate
map `V(ψ)` on `k`-points is injective. Then for every abelian variety `B` over `k`, every
homomorphism `q : G ⟶ B` and every `x ∈ V(G)` with `V(ψ ≫ P'.quotientMap) x = 0`, also
`V(q) x = 0`.

Throughout, `V(-)` is `GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ` applied to
`CommGroupScheme.groupHom` of a homomorphism, and `V(M)` is
`GroupScheme.Tate.PrimeAdic.Rational M.toGrp (Over.mk (𝟙 _)) ℓ`.

## Route

The proof takes a different route from the argument on the statement's Markdown page. It
does not use the Chevalley decomposition of `G` or the exactness of Tate modules along it.
Write `f = ψ ≫ P'.quotientMap : G ⟶ A` with `A = P'.quotient`.

1. Let `H` be the identity component of the reduced scheme-theoretic kernel of `f`, with
   inclusion `j : H ⟶ G`. Then `H` is smooth, quasi-compact, connected and commutative, and
   `j ≫ f = 0`.
2. A fixed positive power of every `k`-point of `ker f` lies in `H`. So every `x` with
   `V(f) x = 0` is `V(j) y` for some `y ∈ V(H)`.
3. `j ≫ ψ` factors through the kernel of `P'.quotientMap`, which is a split torus, by a
   homomorphism `φ` with injective Tate map.
4. (Torus target lemma.) If a smooth, quasi-compact, connected commutative group `M` has a
   homomorphism to a split torus with injective Tate map, then every homomorphism from `M`
   to an abelian variety has zero Tate map.
5. Applying step 4 to `M = H` and `j ≫ q` gives `V(q) x = V(q) (V(j) y) = V(j ≫ q) y = 0`.

## Linear algebra

`finrank_le_of_lattice`: let `X` be an abelian group with an injective additive map
`r : X →+ (I → ℤ)`, `I` finite, and let `Λ : X →+ (E →ₗ[K] F)` be additive, where `K` is a
field and `F` is a `K`-vector space of dimension at most one. If no nonzero vector of `E` is
killed by every `Λ χ`, then `E` is finite-dimensional of dimension at most `|I|`.

The image of `r` is a submodule of the free module `I → ℤ`, so it has a basis `b` of some
size `n ≤ |I|` (`Submodule.basisOfPid`, `Basis.card_le_card_of_submodule`). Choose `c t ∈ X`
with `r (c t) = b t`. Every `χ ∈ X` is the integer combination of the `c t` given by the
coordinates of `r χ`, because `r` is injective. So the linear map
`E → (Fin n → F)`, `v ↦ (Λ (c t) v)_t`, is injective, and
`dim E ≤ n · dim F ≤ n ≤ |I|`.

## The additive Tate map

`tateHom T p G H` packages `f ↦ V(f)` as an additive map from the homomorphism group
`G ⟶ H` of commutative group schemes to `ℚ_[p]`-linear maps. Additivity is
`GroupScheme.Tate.PrimeAdic.rationalMap_one` and `rationalMap_mul`. `tateHom_comp` is
`rationalMap_comp`: the Tate map of a composite is the composite of the Tate maps.

## Finite index on points

These results are stated for commutative group objects `G`, `H`, `B` of `Over S`, a test
object `T` and a prime `p`.

`exists_map_eq_nsmul`: let `j : H ⟶ G` have mono underlying morphism, let `f : G ⟶ B`, and
let `e` be a natural number. Assume the `e`-th power of every `T`-point `g` of `G` with
`g ≫ f = 1` is `y ≫ j` for some `T`-point `y` of `H`. Then for every `z` in the integral Tate
module of `G` with `map f z = 0`, `e • z` is `map j y` for some `y` in the integral Tate
module of `H`. Each level `z_n` lies in the kernel of `f`, so lift `z_n ^ e` to `y_n` in `H`.
Since `j` is mono, `y_n` is killed by `p ^ n`, and the `y_n` form a compatible system: both
facts are checked after composing with `j`.

`mem_range_rationalMap`: under the same hypotheses with `e > 0`, the kernel of `V(f)` lies in
the range of `V(j)`. The rational Tate module is `ℚ_[p] ⊗ (integral Tate module)` and
`ℚ_[p]` is flat over `ℤ_[p]` (`padic_flat`). So tensoring the exact sequence
`ker (map f) → (integral Tate module of G) → (integral Tate module of B)` with `ℚ_[p]` stays
exact, and every element of the kernel of `V(f)` comes from `ℚ_[p] ⊗ ker (map f)`. On a pure
tensor `a ⊗ z`, the element `(a / e) ⊗ y` with `map j y = e • z` is a preimage.

## Characters

- `prod_hom_eq_one`: a homomorphism from a product `U ⊗ T` to a commutative group is trivial
  if its restrictions `lift (𝟙 U) 0` and `lift 0 (𝟙 T)` to both factors are trivial. Every
  point of `U ⊗ T` is the product of its two components.
- `grp_one_eq_zero`: the trivial homomorphism to a commutative group object is the zero
  morphism of `Grp (Over S)`.
- `character_eq_zero`: let `k` be algebraically closed, `π : M ⟶ A` a homomorphism to an
  abelian variety that is flat, surjective and locally of finite presentation, and `e` an
  isomorphism from the kernel of `π` to `U ⊗ T` with `U` unipotent. A character
  `χ : M ⟶ 𝔾_m` that is trivial on the factor `T` of the kernel is zero. It is trivial on `U`
  by `IsUnipotent.rationalCharacter_eq_zero`, hence trivial on the kernel by
  `prod_hom_eq_one`. So it descends along `π` to a homomorphism `χ' : A ⟶ 𝔾_m`
  (`GroupScheme.FppfHomDescent.hom` and `fac`). Now `𝔾_m` is affine
  (`SplittingAssembly.isAffine_of_isTorus`), and `A` is connected (it is geometrically
  connected over `k`), reduced (`isReduced_of_smooth_over_field`) and proper. So the
  underlying morphism of `χ'` factors through the unit point
  (`Langlands.AlgebraicGeometry.affineMap_eq_constant_of_proper_connected_reduced`), and `χ'` is
  trivial. Hence so is `χ = π ≫ χ'`.

## The torus target lemma

`rational_gm_finrank`: for `k` algebraically closed with `(ℓ : k) ≠ 0`, the rational Tate
module of `𝔾_m` is finite-dimensional of dimension at most one. The integral Tate module is
isomorphic to `ℤ_[ℓ]` (`nonempty_gm_integralEquiv`), so the rational one is isomorphic to
`ℚ_[ℓ] ⊗ ℤ_[ℓ]`, which has dimension one.

`rationalMap_eq_zero_of_torus`: let `k` be algebraically closed with `(ℓ : k) ≠ 0`, `M` a
smooth, quasi-compact, connected commutative group scheme over `Spec k`, `J` a finite type,
and `φ : M ⟶ 𝔾_m^J` a homomorphism to a split torus with `V(φ)` injective. Then
`V(q) = 0` for every homomorphism `q` from `M` to an abelian variety `B`.

1. Chevalley's theorem (`Langlands.AbelianScheme.commutativeChevalley`) gives a smooth
   surjective `π : M ⟶ A` onto an abelian variety whose kernel is smooth, affine and connected.
   The kernel is commutative, hence nilpotent
   (`GroupScheme.isNilpotentGroupScheme_of_isCommMonObj`), so
   `GroupScheme.nilpotentPerfectFieldProduct` gives an isomorphism of the kernel with `U ⊗ T`,
   `U` unipotent and `T` a torus. `T` is split since `k` is separably closed
   (`GroupScheme.toriAreSplit_of_isSepClosed`): `T ≅ 𝔾_m^I` with `I` finite. Let
   `ιT : 𝔾_m^I ⟶ M` be the composite inclusion through `T`, the kernel and `M`.
2. A character `χ : M ⟶ 𝔾_m` with `ιT ≫ χ = 0` is zero, by `character_eq_zero`. So
   `χ ↦ ιT ≫ χ`, followed by the character lattice identification
   `splitTorus.characterLatticeEquiv` with `I → ℤ`, is an injective additive map `r`.
3. If `v ∈ V(M)` is killed by `V(χ)` for every character `χ`, then `V(φ) v = 0`. Indeed
   `φ = Σ_i (φ ≫ proj_i) ≫ single_i` (`splitTorus.sum_proj_comp_single`), and each
   `φ ≫ proj_i` is a character. So `v = 0` by injectivity of `V(φ)`.
4. `finrank_le_of_lattice` with `Λ = tateHom` and `rational_gm_finrank` gives
   `dim V(M) ≤ |I|`.
5. `ιT` is a monomorphism: the isomorphisms, the kernel inclusion and `lift 0 (𝟙 T)` (which
   has the retraction `snd`) are monomorphisms. So `V(ιT)` is injective
   (`rationalMap_injective_of_mono`). `V(𝔾_m^I)` contains a linearly independent family indexed
   by `I` (`exists_linearIndependent_rational_splitTorus`), whose image in `V(M)` is linearly
   independent with `|I| = dim V(M)` elements, hence spans. So `V(ιT)` is surjective.
6. `ιT ≫ q = 0` because homomorphisms from a split torus to an abelian variety vanish
   (`Langlands.AbelianScheme.splitTorusAbelianHomZero`). Every `v ∈ V(M)` is `V(ιT) w`, so
   `V(q) v = V(ιT ≫ q) w = 0`.

## The identity component of the reduced kernel

Section `KernelComponent`: `k` is algebraically closed (hence perfect), `G` and `A` are
commutative group schemes over `Spec k`, `G` is smooth and `A` is separated, and
`f : G ⟶ A`.

- The kernel `CommGroupScheme.kernel f` is closed in `G`
  (`GroupScheme.kernelι_isClosedImmersion`), hence locally of finite type, and quasi-compact
  when `G` is.
- `reducedKernel f` is `GroupScheme.reducedSubgroup` of the kernel. It is smooth
  (`ReducedSubgroup.smooth_reducedSubgroup`) and quasi-compact when `G` is.
- The underlying group scheme of `kernelComponent f` is `reducedKernelIdentityComponent (CommGroupScheme.groupHom f)`, the identity component of `reducedKernel f`. It is
  commutative by `GroupScheme.isCommMonObj_of_mono`, since its inclusion `componentToKernel f`
  into the kernel is a closed immersion. `kernelComponentι f` is its inclusion into `G`, a
  closed immersion with `kernelComponentι f ≫ f = 0` (`CommGroupScheme.kernelι_comp`).
- `smooth_kernelComponent` and `quasiCompact_kernelComponent` follow because the identity
  component is open and closed in the reduced kernel.
  `connectedSpace_kernelComponent` is
  `IdentityComponent.FiniteType.connectedSpace_identityComponent`.
- `exists_pow_lift` (for `G` quasi-compact): there is `e > 0` such that for every `k`-point
  `g` of `G` with `g ≫ f = 1`, `g ^ e` is the image of a `k`-point of `kernelComponent f`.
  `IdentityComponent.exists_pos_pow_lift_of_isOpenImmersion`, applied to the smooth
  quasi-compact group `reducedKernel f` and the open immersion of its identity component,
  supplies `e`. The point `g` is the image of a kernel point (`GroupScheme.kernelPointsEquiv`),
  which factors through the reduced subgroup because `Spec k` is reduced
  (`ReducedSubgroup.liftOver`). Its `e`-th power lifts to the identity component.

## Assembly

`tateInjectiveSemiabelianKernel`: put `f = ψ ≫ P'.quotientMap`. The abelian variety
`P'.quotient` is proper, hence separated, and `G` is smooth and quasi-compact, so the section
above applies. Let `j = kernelComponentι f` and `H = kernelComponent f`.

1. By `exists_pow_lift` and `mem_range_rationalMap`, `x = V(j) y` for some `y ∈ V(H)`.
2. `(j ≫ ψ) ≫ P'.quotientMap = j ≫ f = 0`, so `j ≫ ψ` lifts through the kernel inclusion of
   `P'.quotientMap` (`CommGroupScheme.kernelLift`). Composing with `P'.torusIso.inv` gives
   `φ : H ⟶ 𝔾_m^{ULift (Fin P'.torusRank)}` with
   `φ ≫ P'.torusIso.hom ≫ kernelι = j ≫ ψ`.
3. `V(j ≫ ψ) = V(ψ) ∘ V(j)` is injective: `V(ψ)` is injective by hypothesis and `V(j)` because
   `j` is a closed immersion. Since `V(j ≫ ψ) = V(P'.torusIso.hom ≫ kernelι) ∘ V(φ)`, the map
   `V(φ)` is injective.
4. `rationalMap_eq_zero_of_torus`, applied to `H` (smooth, quasi-compact and connected by the
   section above), `φ`, `B` and `j ≫ q`, gives `V(j ≫ q) = 0`. Hence
   `V(q) x = V(q) (V(j) y) = V(j ≫ q) y = 0`.

The proof uses the standard axioms `propext`, `Classical.choice` and `Quot.sound` only.
