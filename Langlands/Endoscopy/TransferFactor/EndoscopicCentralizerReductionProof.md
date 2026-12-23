# Reduction of the endoscopic centralizer step: proof

Module `Langlands.Endoscopy.TransferFactor.EndoscopicCentralizerReductionProof`.

`Langlands.Endoscopy.TransferFactor.endoscopicCentralizerReduction` proves
`EndoscopicCentralizerReductionStatement.{u}` (module
`Langlands.Endoscopy.TransferFactor.EndoscopicCentralizerReduction`). That statement is the implication

`RegularCentralizerNormalizerStatement → ConjugatingIsoMaximalTorusStatement →
ConjugatingIsoRootsStatement → EndoscopicCentralizerLeTorusStatement`.

The conclusion `EndoscopicCentralizerLeTorusStatement` says the following. Take data satisfying
`IsQuasiSplitTransferData`, a strongly regular `γ_G` and a choice `c` satisfying
`IsQuasiSplitChoice` for `(γ_H, γ_G)`. Then the centralizer of `γ_H` in `H(K)` lies in the image of
`T_H(K)`. This is the remark in Langlands–Shelstad, *On the definition of transfer factors*,
Math. Ann. 278 (1987), §1.3, that `γ_H` is strongly regular in `H` when it is strongly
`G`-regular. The statement's page gives the provenance of the three hypotheses. The first one is
Springer–Steinberg, *Conjugacy classes*, II.4.1(a).

The proof follows the argument outlined on the statement's page. Most of the work is done over the
separable closure `K`, in `mem_range_of_commute_of_regular`. Below, `f : T_H → T` is the embedding
`c.embedding`, `f_K` is its base change, `δ_H` is the `K`-point of `T_H` with `i_H(δ_H) = γ_H`, and
`γ_T = f(δ_H)`.

## Lattice lemmas

- `latticePairing_comp_hom`: for `f : T → T'`, `⟨χ, ν ∘ f⟩ = ⟨χ ∘ f, ν⟩` for a character `χ` of
  `T'` and a cocharacter `ν` of `T`.
- `eq_zero_of_two_zpow_eq_one`: `2^n = 1` in `ℂ^×` only for `n = 0`. It compares absolute values.
- `eq_zero_of_pairing_comp_eq_zero`: let `P` be a root pairing over `ℤ` on `X × Y`, `A : Y' → Y`
  additive, and `d` an injective homomorphism on `Hom(Y, ℂ^×)` that factors through restriction
  along `A`. Then a weight `χ` with `⟨χ, A y⟩ = 0` for all `y` is zero. The proof applies `d` to
  `s = 2^{⟨χ, ·⟩}`. Since `s ∘ A = 1`, we get `s = 1`, so `⟨χ, ·⟩ = 0`, and the pairing is perfect.
- `RootPairing.reflection_ne_one'`: a reflection of a root pairing over `ℤ` is not the identity,
  since it sends `α` to `-α` and `⟨α, α^∨⟩ = 2`.

## Weyl group elements are realized by normalizing points

`exists_normalizingPoint_of_mem_weylGroup`: suppose every reflection of a root pairing `P` on `M` is
realized by a point normalizing `i : T → G`, through a map `φ` from the characters of `T` to `M`.
Then so is every element of the Weyl group of `P`. The proof is by induction on the Weyl group
(`RootPairing.weylGroup.induction`). The identity is realized by the point `1`, and products by
products of points (`IsNormalizingPoint.mul`).

## Matching roots

- `root_eq_of_coroot`: let `P` (with finitely many roots) on `(X_H, Y_H)` and `Q` on `(X, Y)` be
  root pairings over `ℤ`. Let `φ : X → X_H` and `ψ : Y_H → Y` be additive maps, adjoint for the two
  pairings, such that `φ` maps the roots of `Q` onto the roots of `P`. If `Q^∨_k = ψ(P^∨_j)`, then
  `P_j = φ(Q_k)`. The proof uses Mathlib's `Module.eq_of_mapsTo_reflection_of_mem`. Both `P_j` and
  `φ(Q_k)` take the value `2` on `P^∨_j`. The reflection of `X_H` defined by `P^∨_j` and `φ(Q_k)`
  preserves the roots of `P`, because it is `φ` of the reflection of `Q` in `Q_k`. The uniqueness
  of divisors needed there holds because `X_H` is reflexive (`Module.IsReflexive.of_isPerfPair`)
  and torsion free.
- `exists_eq_of_mem_range_of_card`: let `φ` be injective, and let it map a family `r_Q : I ↪ X` into
  a finite family `r_P : J ↪ X_H`. If some `I'` embeds into `I` and is equivalent to `J`, then every
  member of `r_P` is the image of a member of `r_Q`. This follows by comparing cardinalities
  (`Set.eq_of_subset_of_ncard_le`).
- `map_reflection_of_adjoint`: pulling back along such a `φ` carries the reflection in a root `α`
  of `Q` to the reflection in `β = φ(α)`, if `α^∨ = ψ(β^∨)`.

## Points with small centralizers

These lemmas are about a monomorphism `i : T → G` and a point `t ∈ T(K)` whose centralizer in
`G(K)` lies in `i(T(K))`.

- `eq_refl_of_isNormalizingPoint_of_fixes`: suppose `n` normalizes `i` through an automorphism `θ`
  of `T` that fixes `t`. Then `n` commutes with `i(t)`, so it lies in `i(T(K))`. Hence `n` lies in
  the centralizer of `i` (`range_le_torusCentralizer`, `mem_torusCentralizer_base_iff`), and
  `θ = id` by `IsNormalizingPoint.unique`.
- `comp_groupHom_eq_of_characterValue`: suppose characters separate the `K`-points of `T`. Then `θ`
  fixes `t` once `χ(θ⁻¹ t) = χ(t)` for every character `χ`.
- `characterAut_refl`: the identity of `T` acts as the identity on characters.
- `characterValue_root_ne_one`: let `P` be a root pairing on the lattices of `T` whose reflections
  are realized by points normalizing `i`. Then no root `α` of `P` has `α(t) = 1`. If it did, the
  reflection `χ ↦ χ - ⟨χ, α^∨⟩ α` would fix `t`, so the point realizing it would force the
  reflection to be the identity. This contradicts `RootPairing.reflection_ne_one'`.
- `eq_refl_of_commute_of_weyl` moves the Weyl argument along `f : T_H → T`. Let `g ∈ H(K)`
  normalize `i_H : T_H → H` through `σ` and commute with `i_H(δ)`, where `t = f(δ)`. Let `σ` act on
  characters as an element `w` of the Weyl group of a root datum `P` of `T_H`. Suppose the
  reflections of `P` pull back along `f` the actions of points normalizing `i`. Then `σ = id`. The
  steps:
  1. `σ` fixes `δ`, because `g` commutes with `i_H(δ)` and `i_H` is a monomorphism.
  2. `exists_normalizingPoint_of_mem_weylGroup` gives a point `n` normalizing `i` through some `θ`
     with `θ^* ∘ f^* = f^* ∘ σ^*` on characters.
  3. So `θ` fixes `t = f(δ)` (`comp_groupHom_eq_of_characterValue`), and `θ = id`.
  4. So `σ^*` is the identity on `f^*` of every character. By `latticePairing_comp_hom` and the
     perfect pairing of `T`, `σ` fixes every cocharacter of `T_H`, provided `ν ↦ ν ∘ f` is
     injective.
  5. `T_H` is split, so `eq_refl_of_comp_hom_eq` (module
     `Langlands.GroupScheme.Reductive.RootDatumWeylLift`) gives `σ = id`.

## The reduction over a separably closed field

`mem_range_of_commute_of_regular` works over a separably closed `K`. Its data:

- `i : T → G`, a monomorphism;
- `i_H : T_H → H`, a split maximal torus of the connected reductive `H`;
- `f : T_H → T`, a homomorphism;
- `R`, a root pairing on the lattices of `T` with the lattice pairing, whose reflections are
  realized by points normalizing `i`;
- `Q`, a finite subpairing of `R` whose roots pull back along `f` to roots of `i_H`;
- `P`, a root datum of `i_H` (`IsRootDatumOf`) whose coroots, indexed by some `I' ≃ J`, are carried
  by `ν ↦ ν ∘ f` to coroots of `Q`.

It assumes that pulling back along `f` is injective on characters and on cocharacters, that
characters separate `T(K)`, and that the centralizer of `t = f(δ)` in `G(K)` lies in `i(T(K))`. It
shows that every `g ∈ H(K)` commuting with `i_H(δ)` lies in `i_H(T_H(K))`. The steps:

1. By counting (`exists_eq_of_mem_range_of_card`), every root of `P` is `φ` of a root of `Q`, with
   `φ = f^*`. By `root_eq_of_coroot`, the root of `P` with coroot `P^∨_j` is `φ` of the root of
   `Q` whose coroot is `ψ(P^∨_j)`, with `ψ = (· ∘ f)`.
2. So every root of `i_H` is `β ∘ f` for a root `β` of `R`, and its value at `δ` is `β(t)`
   (`Lie.characterValue_comp`). This is not `1` by `characterValue_root_ne_one`.
3. `RegularCentralizerNormalizerStatement` therefore gives an automorphism `σ` with
   `IsNormalizingPoint i_H g σ`.
4. `Langlands.GroupScheme.weylGroup` (the Weyl group of `i_H` is that of `P`) and `weylAction_eq`
   show that `σ` acts on characters as an element of the Weyl group of `P`.
5. By `map_reflection_of_adjoint`, the reflections of `P` pull back the actions of points
   normalizing `i`. So `eq_refl_of_commute_of_weyl` gives `σ = id`.
6. Hence `g` centralizes `i_H`. By `torusCentralizer_carrier_base` and `maximalTorusCentralizer`, a
   maximal torus is its own centralizer, so `g ∈ i_H(T_H(K))`.

## Points over `K`

These lemmas compare `K`-points of a group `G` over `F` with `K`-points of `G_K`, through
`basePoints`.

- `mem_range_iff_basePoints`: membership in the image of `T(K)` corresponds to membership in the
  image of `T_K`.
- `commute_iff_basePoints`: commuting with the image of `p ∈ T(K)` corresponds to commuting in
  `G_K(K)`.
- `affinePointsTarget_galoisExtend`: extending coefficients from `F` to `K` commutes with the maps
  on points.

## Consequences of the admissible choices

- `characters_separate_lattice`: the homomorphisms `Y → ℂ^×` separate the points of the coweight
  lattice `Y` of a root pairing over `ℤ`. It uses `2^{⟨x, ·⟩}` and the perfect pairing.
- `transported_coroots`: take `h` and `e` from `IsQuasiSplitChoice.dualTorus_eq`, with
  `IsConjugatingIso dH c.inclusionH h e`. The transport `A = cocharacterTransport dH e c.embedding`
  of cocharacters is injective. It carries each pinned coroot of `H` to a coroot of
  `c.rootDatumH`, through an injection of the pinned root index into `rootFinsetFrom`. The field
  `deltaIIITwo` of the choice gives a dual splitting of the endoscopic group for `c.rootDatumH`;
  `IsQuasiSplitTransferData.dualH` gives one for the pinned root datum of `H`. The centralizer
  property of the first, with the identity in `dualTorus_eq`, shows that every element of the
  pinned dual torus of `H` is `s ∘ A` for some `s`. So `A` is injective by
  `characters_separate_lattice`. The two descriptions of roots of the dual splittings
  (`roots_eq`) then carry the pinned coroots to coroots of `c.rootDatumH`.
- `eq_zero_of_embedding_comp_eq_zero`: a character `χ` of `T_K` with `χ ∘ f_K = 0` is `0`. The
  embedding `c.dualTorus` is injective, and by `dualTorus_eq` it factors through restriction along
  `A`. Since `⟨χ, A y⟩ = ⟨χ ∘ f_K, y ∘ e⟩ = 0`, `eq_zero_of_pairing_comp_eq_zero` applies.

## The statement

`endoscopicCentralizerReduction` takes the three hypotheses and the data of
`EndoscopicCentralizerLeTorusStatement`.

1. `transported_coroots` gives `e`, the injectivity of `A` and the coroot injection `f`.
   `ConjugatingIsoMaximalTorusStatement` makes `c.inclusionH` a maximal torus.
   `maximalTorusBaseChange` makes `c.inclusionH` and `c.inclusion` maximal over `K`.
2. Over `K`, `H_K` is connected reductive (`IsConnectedReductive.baseChange_fieldPoint`), and
   `T_{H,K}` and `T_K` are split (`isSplitTorus_baseChange_of_isSepClosure`).
   `rootDatumExistence` gives a root datum `P` of `T_{H,K}` in `H_K`.
3. `ConjugatingIsoRootsStatement` gives a bijection `fH` from the pinned root index of `H` to the
   index of `P`, under which the pinned coroots go to those of `P` along `e`. Combined with
   `transported_coroots`, this gives the hypothesis on coroots of `mem_range_of_commute_of_regular`.
4. `choiceCentralizerLeTorus` (module `Langlands.Endoscopy.TransferFactor.ChoiceCentralizerProof`)
   bounds the centralizer of `γ_T` in `G(K)`. It is moved to `G_K` by the lemmas on points.
5. The roots of `c.rootDatumH` lie in `rootFinsetFrom` (`IsQuasiSplitChoice.rootsH`), so they
   pull back to roots of `T_{H,K}`. `c.rootDatumH` is a subpairing of `c.rootDatum`
   (`IsQuasiSplitChoice.rootSubpairing`), and `c.rootDatum` is a root datum of `c.inclusion` over
   `K` (`IsQuasiSplitChoice.rootDatum`).
6. Injectivity on characters is `eq_zero_of_embedding_comp_eq_zero`. Injectivity on cocharacters
   follows from that of `A`, since `e` is an isomorphism. Characters separate `T_K(K)` by
   `EquivariantCharacterValueDescent.eq_of_characterValue_eq`.
7. `mem_range_of_commute_of_regular`, applied with `R = c.rootDatum`, `Q = c.rootDatumH`, `t = γ_T`
   and `δ = δ_H`, puts the image of `g` in the image of `T_{H,K}`. `mem_range_iff_basePoints` then
   gives the conclusion over `F`.

`lean_check` of `endoscopicCentralizerReduction` reports the axioms `propext`, `Classical.choice`
and `Quot.sound` only.
