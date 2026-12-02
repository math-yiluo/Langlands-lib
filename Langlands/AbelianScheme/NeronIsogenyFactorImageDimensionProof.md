# Proof: the special image of an isogeny-factor endomorphism has dimension at least `dim A`

The theorem `Langlands.AbelianScheme.neronIsogenyFactorImageDimension` proves
`Langlands.AbelianScheme.NeronIsogenyFactorImageDimensionStatement` (module
`Langlands.AbelianScheme.NeronIsogenyFactorImageDimensionStatement`), unchanged. The proof
contains no `sorry` and no new axioms; it uses the axioms `propext`, `Classical.choice` and
`Quot.sound`.

## The statement

`W` is a discrete valuation ring with fraction field `L`; `A` and `J` are abelian varieties over
`L` with `i ≫ f = n • 𝟙 A` for `f : J ⟶ A`, `i : A ⟶ J`, `n > 0`, and `A` is smooth of relative
dimension `d`. `N` is a Néron model of `J` over `W`, and `ε` is the endomorphism of `N` whose
generic fibre is `f ≫ i`. For an algebraically closed field `Ω` with `τ : κ →+* Ω` (`κ` the
residue field of `W`), `b : Spec Ω ⟶ Spec W` is the geometric point over the closed point and
`j : G ⟶ N_Ω` is a relative identity component of the base change `N_Ω` of `N` along `b`, where
`G` has a split semiabelian presentation. `ε₀ : G ⟶ G` satisfies `ε₀ ≫ j = j ≫ ε_Ω`. The
conclusion is `d ≤ topologicalKrullDim (range ε₀)`, where the range of the underlying map of
points of `ε₀` carries the subspace topology.

## Route

The proof produces a strict chain of `d + 1` points of `G` in which each point specializes to
the previous one, on which `ε₀` agrees with multiplication by `n`. Multiplication by `n` on `G`
is locally quasi-finite, so the images form a strict chain of `d + 1` points of `range ε₀`, and
a strict chain of length `d` bounds the topological Krull dimension from below.

The chain comes from the Néron model `N`. Let `E ⊆ N` be the closed subscheme where `ε` and
multiplication by `n` agree. It contains the image of the generic fibre `A ⟶ J ≅ N_L`, because
`ε` restricted to `A` through `i` is `i ∘ f ∘ i = n · i`. A chain of length `d` at the unit point
of `A`, followed by the specialization of the generic unit point of `N` to the special one,
gives a strict chain of length `d + 1` in `N` ending at the unit `e_N(s)` of the special fibre.
Krull's principal ideal theorem at `e_N(s)`, applied to a uniformizer of `W`, gives a strict
chain of length `d` of generizations of `e_N(s)` in the special fibre, all in the closure of the
image of `A`, hence in `E`. This chain lifts to `N_Ω`, starting at the unit of `G`; all lifted
points generalize the unit, so they lie in the open subscheme `G`.

This route differs from the argument sketched on the statement's page, which bounds the image
of `n - ε₀` by the special fibre of the schematic closure of `ker f`. That argument needs the
inequality between the dimensions of the special and generic fibres of a flat scheme over a
discrete valuation ring. The route above needs only Krull's principal ideal theorem in a local
ring of `N`, the stalk dimension of a smooth variety at a closed point, and the facts that flat
morphisms are generalizing and locally quasi-finite morphisms have discrete fibres.

## The implemented proof

The proof is the term `neronIsogenyFactorImageDimension`, after `generalize` replaces the
geometric point `Spec.map (ofHom τ) ≫ Spec.algebraMap W κ` by a variable `b`. Throughout,
morphisms of commutative group schemes are compared through their underlying scheme morphisms
`CommGroupScheme.hom`, and points through `Scheme.Hom.comp_apply`.

**Step 1 (the generic fibre equalizes `ε` and `[n]`).** With `uS = hom (commHom i ≫
N.genericIso.hom) : A ⟶ N_L` and `ιN = uS ≫ pullback.fst : A ⟶ N`, the hypotheses
`i ≫ f = n • 𝟙` and the generic-fibre equation for `ε` give
`(commHom i ≫ N.genericIso.hom) ≫ ε_L = (commHom i ≫ N.genericIso.hom) ≫ (n • 𝟙)` by
`Preadditive.nsmul_comp` and `Preadditive.comp_nsmul`. The helper `comp_fst_eq_of_baseChange`
transports this along the projection `N_L ⟶ N` and gives `ιN ≫ hom ε = ιN ≫ hom (n • 𝟙 N)`.

**Step 2 (the equalizer is closed).** Let `lift₀ = pullback.lift (hom ε) (hom (n • 𝟙 N))` into
`N ×_W N` and `eS` the projection of `pullback (diagonal N) lift₀` to `N`. The diagonal of the
separated scheme `N` is a closed immersion, so `eS` is a closed immersion and `range eS` is
closed. `eS` equalizes `hom ε` and `hom (n • 𝟙 N)` (from `pullback.condition`), and every point
`ιN a` lies in `range eS`: by Step 1, `ιN` factors through the pullback.

**Step 3 (a chain at the unit of `A`).** The unit point of `A` is closed: the image of the unit
section over the one-point space `Spec L` is closed because the unit section is a closed
embedding. The Library's `fieldSmoothClosedPointStalkDimension` gives that the local ring of `A`
at this point has Krull dimension `d`, so
`SpecializationChain.exists_chain_of_le_ringKrullDim_stalk` gives a strict chain
`a 0 = e_A, a 1, …, a d` of generizations. The points `ιN (a k)` are still distinct: the
projection `N_L ⟶ N` is an embedding (a base change of the preimmersion `Spec L ⟶ Spec W`,
`IsPreimmersion.of_isLocalization`), and `uS` followed by the inverse of `N.genericIso` is `i`,
so `ιN (a (k + 1)) = ιN (a k)` would give `i (a (k + 1)) = i (a k)` and then, applying `f`,
equal images under multiplication by `n` on `A`. Multiplication by `n` on `A` is finite (the
Library's `fieldMultiplicationIsogeny`), so locally quasi-finite, and
`SpecializationChain.eq_of_specializes_of_apply_eq` would make `a (k + 1) = a k`.

**Step 4 (unit points and a uniformizer).** Let `π` be a uniformizer of `W`, `s` the closed
point of `Spec W`, `z = e_N(s)` the unit point of `N` over `s`, and `sec` the pullback of `π` to
a global section of `N`. A point `x` of `N` lies in the basic open set of `sec` exactly when
`π` is not in the prime of `W` under `x`, that is, when `x` lies over the generic point. So
`z` is not in the basic open set, while `ιN (a 0) = e_N(η)`, the unit over the image of
`Spec L`, is (`π` is invertible in `L`). Here `ιN (a 0) = e_N(η)` because `ιN` maps the unit of
`A` to the unit of `N` (`IsMonHom.one_hom` and the helper `unit_baseChange_fst`).

**Step 5 (Krull's principal ideal theorem).** The chain `c = (z, ιN (a 0), …, ιN (a d))` of
`d + 2` points is strict: `ιN (a 0) ⤳ z` is the image of the specialization of the generic
point of `Spec W` to `s` under the unit section, and `ιN (a 0) ≠ z` because exactly one of them
lies in the basic open set. `N` is locally Noetherian, being locally of finite type over `W`
(`LocallyOfFiniteType.isLocallyNoetherian`). So `SpecializationChain.exists_chain_in_zeroLocus`
gives a strict chain `y 0 = z, y 1, …, y d` of generizations of `z`, all outside the basic open
set of `sec`, and all specializations of `ιN (a d)`. Then every `y k` lies in the closed set
`range eS`, since `ιN (a d)` does, and every `y k` lies over `s`, since the only prime of `W`
containing `π` is the maximal ideal (`eq_closedPoint_of_mem`).

**Step 6 (lifting to `G`).** `Spec κ ⟶ Spec W` is a closed immersion
(`IsClosedImmersion.spec_of_surjective`), `Spec Ω ⟶ Spec κ` is flat (`Flat.SpecMap_iff`;
modules over a field are flat), and every point of `Spec Ω` maps to `s`. Since all `y k` lie
over `s`, `SpecializationChain.exists_lift_pullback_fst` lifts the chain to points `x k` of
`N_Ω`, with `x 0` the image under `j` of the unit point of `G`: that point projects to
`e_N(s) = y 0` (unit sections are preserved by `j` and by base change). As `j` is an open
immersion (`IsRelativeIdentityComponent.isOpenImmersion`) and every `x k` generalizes `x 0`
(the helper `specializes_zero`), every `x k` lies in the open set `range j`; write
`x k = j (gp k)`. Specializations pull back along the open embedding `j`, and the `gp k` are
distinct because their images `y k` are.

**Step 7 (`ε₀ = [n]` on the chain).** Let `mG = hom (n • 𝟙 G)`. Both `ε₀` and `mG` are
compatible with `j` (`ε₀ ≫ j = j ≫ ε_Ω` and `(n • 𝟙 G) ≫ j = j ≫ (n • 𝟙)`). For a morphism
`t : T ⟶ G` whose composite to `N` factors through `eS`, `t ≫ hom ε₀ = t ≫ mG`. Indeed, `j` is a
monomorphism, and after composing with `j` the two sides agree on both projections of the fibre
product `N_Ω = N ×_W Spec Ω`: on the first by the equalizer property of `eS` (helpers
`hom_baseChange_map_fst`, `hom_nsmul_baseChange_fst`), on the second because both morphisms lie
over `Spec Ω` (`hom_baseChange_map_snd`, `hom_nsmul_baseChange_snd`). For the point `gp k`, whose
image in `N` is `y k ∈ range eS`, `Scheme.Pullback.exists_preimage_pullback` gives a point of
the fibre product of `eS` and `G ⟶ N` over `gp k`, and the previous sentence applied to its
second projection gives `ε₀ (gp k) = mG (gp k)`.

**Step 8 (conclusion).** `G` is separated and locally of finite type over `Ω`, as the composite
of the open immersion `j` with the structure morphism of `N_Ω`. The helper
`groupHom_nsmul_id` identifies `mG` with `multiplication G (n : ℤ)`, which is locally
quasi-finite by `SplitSemiabelianMultiplication.locallyQuasiFinite_multiplication`. The points
`mG (gp k) = ε₀ (gp k)` lie in `range ε₀`; they form a chain of generizations by continuity, and
consecutive points are distinct by `SpecializationChain.eq_of_specializes_of_apply_eq`. So
`SpecializationChain.le_topologicalKrullDim_subset_of_chain` gives
`d ≤ topologicalKrullDim (range ε₀)`.

## Helper lemmas

Namespace `Langlands.AbelianScheme.NeronIsogenyFactorImageDimension`; `b : T ⟶ S` is a morphism
of schemes and the group schemes are commutative group schemes over `S`.

- `hom_baseChange_map_fst b φ`, `hom_baseChange_map_snd b φ`: the underlying morphism of the
  base change of `φ : G ⟶ H` commutes with the first projection
  (`… ≫ pullback.fst H.X.hom b = pullback.fst G.X.hom b ≫ hom φ`) and preserves the second.
- `hom_nsmul_baseChange_fst b G n`, `hom_nsmul_baseChange_snd b G n`: the same for
  multiplication by `n` on the base change, compared with multiplication by `n` on `G` (through
  the Library's `multiplication_baseChange`).
- `comp_fst_eq_of_baseChange b φ n v h`: for `v : X ⟶ pullback N.X.hom b` equalizing the base
  change of `φ` and multiplication by `n`, `v ≫ pullback.fst` equalizes `hom φ` and
  `hom (n • 𝟙 N)`.
- `unit_baseChange_fst b G`: the unit section of the base change, followed by the first
  projection, is `b ≫` the unit section of `G`.
- `specializes_zero x h i`: in a chain of generizations `x (i + 1) ⤳ x i`, every point
  generalizes `x 0`.
- `eq_closedPoint_of_mem hπ p hp`: a prime of a discrete valuation ring containing a nonzero
  element is the maximal ideal.

## Modules used

`Langlands.AlgebraicGeometry.SpecializationChainDimension`, `StalkSpecializationChain` and
`SpecializationChainLifting` (chains of specializations), and
`Langlands.AbelianScheme.SplitSemiabelianMultiplication` (multiplication by `n` on `G`), together
with the Library's `fieldSmoothClosedPointStalkDimension` and `fieldMultiplicationIsogeny`.

## Sources

The statement is the one on the page of `NeronIsogenyFactorImageDimensionStatement`, which
derives it from step 2 of the argument on the page of
`StrictHenselianIsogenyFactorFiniteKernelStatement`, following the methods of Bosch,
Lütkebohmert and Raynaud, *Néron Models* (1990), §7.3 and §7.4 (registered as
`bosch-lutkebohmert-raynaud-1990-neron-models`). The proof above follows no printed proof: it
replaces the schematic-closure argument of that page by the equalizer of `ε` and `[n]`,
Krull's principal ideal theorem in the local ring of `N` at the special unit point, and the
lifting of generizations along the flat map to the geometric special fibre. Its inputs with a
literature source are:

- J. S. Milne, *Abelian Varieties*, in *Arithmetic Geometry* (1986), corrected version of
  January 2, 2022 (registered as `milne-abelian-varieties-1986-author-2022`), Theorem 8.2,
  p. 13: multiplication by a positive integer on an abelian variety over a field is an
  isogeny, through the Library's `fieldMultiplicationIsogeny` (used for `A` in Step 3 and for
  the abelian quotient of `G` in `SplitSemiabelianMultiplication`);
- the Library's `fieldSmoothClosedPointStalkDimension` (the local ring of a scheme smooth of
  relative dimension `d` over a field has dimension `d` at closed points), with the sources
  given on the page of `FieldSmoothClosedPointStalkDimensionStatement`;
- Krull's height theorem, in the form of Mathlib's
  `PrimeSpectrum.exist_ltSeries_mem_one_of_mem_last`, and the Mathlib facts that flat morphisms
  are generalizing (`Flat.generalizingMap`) and that locally quasi-finite morphisms have
  discrete fibres (`Scheme.Hom.isDiscrete_preimage_singleton`).
