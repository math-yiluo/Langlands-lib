# The kernel form of the orthogonality theorem for semiabelian reduction

## Statement

`Langlands.AbelianScheme.StrictHenselianSemiabelianOrthogonalityKernelStatement` is the
kernel form of Grothendieck's orthogonality theorem (SGA 7 I, Exposé IX, Théorème 2.4 b)),
restricted to semiabelian reduction. Let `W` be a strictly Henselian discrete valuation ring
with fraction field `L` (`HenselianLocalRing W` and `IsSepClosed (ResidueField W)`), let `A`
be an abelian scheme over `Spec L` and `N : NeronModel W L A` a Néron model. The statement
asserts

`N.HasGeometricSemiabelianReduction → N.OrthogonalityKernel`.

The hypothesis `NeronModel.HasGeometricSemiabelianReduction` (module
`Langlands.AbelianScheme.PotentialSemistableReductionStatement`) says that some relative
identity component `i : J ⟶ N.geometricSpecialFibre` over `k = AlgebraicClosure
(ResidueField W)` has a `SplitSemiabelianPresentation`, that is, `J` is an extension of an
abelian scheme by a split torus `𝔾_m^μ` over `k`.

The conclusion `NeronModel.OrthogonalityKernel` (module
`Langlands.AbelianScheme.StrictHenselianOrthogonalityKernelStatement`) quantifies over every
prime `ℓ` with `IsUnit (ℓ : W)`, every relative identity component `i : J ⟶
N.geometricSpecialFibre`, every abelian scheme `B` over `Spec k` with a homomorphism
`q : J ⟶ B.toCommGroupScheme`, and every geometric point `s : Spec Ω ⟶ Spec L` with `Ω`
algebraically closed. With

- `V = Tate.PrimeAdic.rationalFixed s (geometricFiberFinite s) torsionFiniteEtale A ℓ hu`, the
  vectors of the rational Tate module `V_ℓ(A)` at `s` fixed by the finite étale fundamental
  group, and
- `I = ⨆ g, LinearMap.range (ρ g - 1)`, the augmentation submodule of the monodromy
  representation `ρ = Tate.PrimeAdic.rationalMonodromyRepresentation s ...`,

it asserts that every `v ∈ V` with `v ∈ I` satisfies `V_ℓ(q) (sp v) = 0`, where
`sp = N.inertiaInvariantTateEquiv s ℓ hℓ hu i hi : V ≃ V_ℓ(J)` is the specialization
isomorphism and `V_ℓ(q) = GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
(CommGroupScheme.groupHom q)`.

The relative identity component in the conclusion is arbitrary. It need not be the one that
carries the semiabelian presentation; the lemma below moves between the two.

## Independence of the identity component

`NeronModel.orthogonalityKernel_of_identityComponent` proves: if, for one fixed relative
identity component `i₀ : J₀ ⟶ N.geometricSpecialFibre`, the vanishing `V_ℓ(q) (sp₀ v) = 0`
holds for every `ℓ`, every `q : J₀ ⟶ B`, every geometric point `s` and every `v ∈ V ∩ I`
(with `sp₀ = N.inertiaInvariantTateEquiv s ℓ hℓ hu i₀ hi₀`), then
`N.OrthogonalityKernel` holds.

Proof. Let `i : J ⟶ N.geometricSpecialFibre` be another relative identity component, `q : J ⟶
B` and `v ∈ V ∩ I`. `IsRelativeIdentityComponent.iso` gives an isomorphism `e : J ≅ J₀` over
the special fibre (`IsRelativeIdentityComponent.iso_hom_comp`); write `φ = e.hom` and
`ψ = e.inv` as homomorphisms of commutative group schemes. Apply
`NeronModel.inertiaInvariantTateEquiv_naturality` (module
`Langlands.AbelianScheme.NeronInertiaTateHomNaturality`) to the identity of `A`, the identity
of the Néron model and the map `φ`, which is compatible with `i` and `i₀`; since the rational
Tate map of `𝟙 A` is the identity (`Tate.PrimeAdic.rationalMap_id`), it gives
`V_ℓ(φ) (sp v) = sp₀ v`. Because `φ ≫ ψ = 𝟙 J`, `GroupScheme.Tate.PrimeAdic.rationalMap_comp`
yields

`V_ℓ(q) (sp v) = V_ℓ(φ ≫ ψ ≫ q) (sp v) = V_ℓ(ψ ≫ q) (V_ℓ(φ) (sp v)) = V_ℓ(ψ ≫ q) (sp₀ v)`,

which vanishes by the hypothesis applied to `ψ ≫ q : J₀ ⟶ B`.

## The reduction

`strictHenselianSemiabelianOrthogonalityKernel_of_toricKernelAugmentation` proves

`StrictHenselianToricKernelAugmentationStatement → SplitSemiabelianTateRankStatement →
  StrictHenselianSemiabelianOrthogonalityKernelStatement`

at a single universe `u`. The first hypothesis says that the preimage, under the
identification `(N.fixedTateEquiv s ℓ hu).trans (N.specialTateEquiv ℓ hℓ)` of `V` with the
rational Tate module of the geometric special fibre, of the rational Tate module of a split
torus `𝔾_m^μ ↪ N.geometricSpecialFibre` lies in `I` (the toric half of Théorème 2.4 a), in
kernel form). The proof uses its consequence
`StrictHenselianToricKernelAugmentationStatement.identityComponent` (module
`Langlands.AbelianScheme.StrictHenselianToricKernelAugmentationStatement`): for a split torus
`t : 𝔾_m^μ ↪ J` in a relative identity component `J`, the preimage under `sp` of the rational
Tate module of the torus lies in `I`. The second says that a smooth commutative group scheme of
relative dimension `n` over an algebraically closed field with a split semiabelian
presentation of torus rank `μ` has a rational Tate module of dimension `2 n - μ`.

### Auxiliary results

The section `StrictHenselianSemiabelianOrthogonalityKernel` contains:

- `map_one_eq_zero` identifies the integral Tate map of the trivial homomorphism with zero by `GroupScheme.Tate.PrimeAdic.map_mul`. The rational version is `GroupScheme.Tate.PrimeAdic.rationalMap_one`.
- `map_injective_of_mono`: if the underlying morphism of a homomorphism `f` of commutative
  group objects is a monomorphism, the integral Tate map of `f` is injective. A Tate vector is
  a compatible family of points, and a point killed by `f` equals the identity after
  composing with `f`, so it is the identity by `cancel_mono`.
- `rationalMap_injective_of_mono`: the rational version, by flatness of `ℚ_ℓ` over `ℤ_ℓ`
  (`GroupScheme.Tate.PrimeAdic.padic_flat` and `Module.Flat.lTensor_preserves_injective_linearMap`).
- `torusCoordinates`: for a finite type `I` and a field `k`, the `ℤ_ℓ`-linear map
  `(I → T_ℓ(𝔾_m)) → T_ℓ(𝔾_m^I)`, `x ↦ ∑ i, T_ℓ(single i) (x i)`, built from the coordinate
  cocharacters `splitTorus.single`.
- `map_proj_torusCoordinates`: `T_ℓ(proj j) (torusCoordinates x) = x j`, from
  `splitTorus.single_comp_proj` (the composite `single i ≫ proj j` is the identity when
  `i = j` and trivial otherwise), `map_comp`, `map_id` and `map_one_eq_zero`. Hence
  `torusCoordinates_injective`.
- `finrank_torusCoordinates_domain`: over a separably closed field with `(ℓ : k) ≠ 0`, the
  space `ℚ_ℓ ⊗_{ℤ_ℓ} (I → T_ℓ(𝔾_m))` is finite dimensional of dimension `|I|`. This uses
  `GroupScheme.Tate.PrimeAdic.nonempty_gm_integralEquiv` (`T_ℓ(𝔾_m) ≃ ℤ_ℓ`) and
  `GroupScheme.Tate.PrimeAdic.finrank_baseChange_pi`.

### Proof of the reduction

The hypothesis `N.HasGeometricSemiabelianReduction` provides a relative identity component
`i : J ⟶ N.geometricSpecialFibre` with a split semiabelian presentation `P`, of torus rank
`μ = P.torusRank`. By `NeronModel.orthogonalityKernel_of_identityComponent` it suffices to
show `V_ℓ(q) (sp v) = 0` for this `i`, every `q : J ⟶ B` and every `v ∈ V ∩ I`.

1. *Invertibility of `ℓ`.* The image of `ℓ` in `k` is nonzero, since it is the image of a
   unit of `W`. From `hu 1`, `ℓ` is a unit of `Γ(Spec L, ⊤)`.
2. *Dimension of `V_ℓ(A)`.* `exists_hasRelativeDimension_of_field` gives a relative
   dimension `g` of `A`, and `Tate.PrimeAdic.geometricPrimeAdicRank` shows that `V_ℓ(A)` at
   `s` is finite dimensional of dimension `2 g`.
3. *Dimension of `V`.* The Néron model is smooth of relative dimension `g`
   (`NeronModel.smoothOfRelativeDimension`), hence so is its geometric special fibre (base
   change along `geometricSpecialPoint W`). The relative identity component `i` is an open
   immersion (`IsRelativeIdentityComponent.isOpenImmersion`), so `J` is smooth of relative
   dimension `0 + g = g` over `k`. By `SplitSemiabelianTateRankStatement`,
   `dim V_ℓ(J) + μ = 2 g`, and `dim V = dim V_ℓ(J)` since `sp` is a linear equivalence.
4. *Dimension of `I`.* The ring `W` contains primitive `ℓ^m`-th roots of unity for every `m`
   (`CommutativeAlgebra.StrictlyHenselianKummerUnits.exists_isPrimitiveRoot`), hence so does
   `L`. `Tate.PrimeAdic.invariantRationalPairing` then gives a nondegenerate bilinear form `β`
   on `V_ℓ(A)` invariant under the monodromy. By
   `LinearAlgebra.finrank_augmentation_add_finrank_fixed`, `dim I + dim V = dim V_ℓ(A)`.
   With steps 2 and 3, `dim I = μ`.
5. *The torus in `J`.* With `I' = ULift (Fin μ)`, let `t : 𝔾_m^{I'} ⟶ J` be the
   isomorphism `P.torusIso` followed by the kernel inclusion `GroupScheme.kernelι` of the
   quotient map `P.quotientMap`. Its underlying morphism of schemes is a monomorphism (an
   isomorphism followed by an equalizer inclusion), and so is the morphism over `Spec k`.
6. *The image of the torus is `I`.* Let `Ψ : ℚ_ℓ ⊗ (I' → T_ℓ(𝔾_m)) → V_ℓ(A)` be the base
   change of `torusCoordinates`, followed by `V_ℓ(t)`, `sp⁻¹` and the inclusion `V ⊆ V_ℓ(A)`.
   Each factor is injective (flatness of `ℚ_ℓ` for the first, `rationalMap_injective_of_mono`
   for the second), so the range of `Ψ` has dimension `μ` by
   `finrank_torusCoordinates_domain`. By `StrictHenselianToricKernelAugmentationStatement.identityComponent`
   applied to `t`, the range of `Ψ` lies in `I`. Since both have dimension `μ`, the range of
   `Ψ` equals `I` (`Submodule.eq_of_le_of_finrank_eq`).
7. *Vanishing.* As `v ∈ I`, there is `x` with `v = sp⁻¹ (V_ℓ(t) w)`, where `w` is the image of
   `x` in `V_ℓ(𝔾_m^{I'})`. Then `V_ℓ(q) (sp v) = V_ℓ(q) (V_ℓ(t) w) = V_ℓ(t ≫ q) w` by
   `GroupScheme.Tate.PrimeAdic.rationalMap_comp`. The homomorphism `t ≫ q` from a split torus
   to an abelian variety over the infinite field `k` is zero (`splitTorusAbelianHomZero`), so
   `V_ℓ(t ≫ q) = 0` by `GroupScheme.Tate.PrimeAdic.rationalMap_one`.

## Source

SGA 7 I, Exposé IX (Grothendieck, *Modèles de Néron et monodromie*; registered transcription
`grothendieck-1972-sga7-i-expose-ix-sections-2-4-transcription`). Théorème 2.4 and its proof,
which immediately follows the theorem, give the two inclusions of the orthogonality theorem.
Part a) of the proof shows that the toric part is orthogonal to the fixed part of the dual,
which is the inclusion (2.4.6). It does so by restricting the biextension pairing (2.4.1)–(2.4.5)
to the special fibre and applying VIII 4.10. Part b) proves equality in (2.4.6) from the left
nondegeneracy (2.4.7) of the special-fibre biextension. Section 2.5 starts from that equality,
recasts it with a polarization as `W = V ∩ V^⊥` (2.5.2), and records the ranks in the diagram
(2.5.4).

The proof implemented here does not use biextensions. It is a conditional rank calculation in
the semiabelian case, in which the toric part `V^t` of `V` is the Tate module of the torus. It
assumes the toric inclusion in kernel form, `StrictHenselianToricKernelAugmentationStatement`,
which gives `V^t ⊆ I`. It also assumes the rank identities (2.1.10)–(2.1.11) in the case of
unipotent rank zero, `SplitSemiabelianTateRankStatement`, which give `dim V = 2 g - μ`. The
`π₁`-invariant nondegenerate form `Tate.PrimeAdic.invariantRationalPairing` then gives
`dim I = 2 g - dim V = μ = dim V^t`, which upgrades the inclusion to `V^t = I`. The kernel form
of the reverse inclusion follows because a homomorphism from a split torus to an abelian
variety is zero.
