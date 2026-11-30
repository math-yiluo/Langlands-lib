# The Katz–Gabber retraction theorem from the special-cover equivalence

The module `Langlands.Correspondence.Laumon.KatzGabberRetraction` proves

- `katzGabberRetractionReduction : KatzGabberRetractionReductionStatement.{u}`, that is,
  `SpecialCoverEquivalenceStatement.{u} → KatzGabberRetractionStatement.{u}`, as
  `katzGabberRetractionStatement_of_specialCoverEquivalence`.

The theorem depends only on `propext`, `Classical.choice` and `Quot.sound`. The route follows
Katz (1986), Corollaries (1.4.7)–(1.4.11), pp. 81–83: the special quotient of `π₁(𝔾_m)` is
identified with the local Galois group, and the retraction is the projection onto it. The
uniqueness clauses are proved by a finite-quotient argument that the module carries out in full.

## Notation

`k` is a finite field of characteristic `p = ringChar k` and `e` an end. `K = endField k`,
`Ω = endGenericClosure k`, `t = gmEndPoint k e`, `Ft = fiber t` (so `π₁(𝔾_m, t) = Aut Ft`),
`Fs` is the fibre functor of the punctured end `η_e` at `fieldGeometricPoint K Ω`, `Φe` is
pullback along `puncturedEndToGm k e` and `ce = pullbackFiberIso … : Φe ⋙ Fs ≅ Ft`.
`ρ = gmLocalMonodromy k e`, `ψ = fieldGaloisToAut K Ω : Gal(Ω/K) ≃ Aut Fs` (a homeomorphism by
`fieldGaloisToAut_isHomeomorph`), `I = (endUnramifiedField k).fixingSubgroup` (inertia),
`G_geom = gmGeometricSubgroup k t`, `N` the kernel of the tame quotient at `e.opposite` and `S`
that of the special quotient (both `coverKernel t …`).

## General lemmas

- `coverKernel_anti`: the kernel of the action on the fibres of a class of covers is antitone in
  the class. (Its normality is the instance `coverKernel_normal` of
  `Langlands.Correspondence.Laumon.TameCoverSurjectivity`.)
- `exists_open_normal_normalCore_le`: in a compact zero-dimensional topological group `H`, for an
  open subgroup `A` of a subgroup `G` there is an open normal `W ≤ H` containing the normal core of
  `A` in `H` with `W ∩ G ⊆ A`. Take an open normal `V` inside an open set cutting out `A`
  (`ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one`) and `W = core(A) ⊔ V`; an
  element `a v` of `W` in `G` has `v ∈ G ∩ V ⊆ A`.
- `coe_apply_eq_of_apply_inv_mul`: if `r' : H →* I` between subgroups takes the value `σ` at `a`
  and `1` at `a⁻¹ g`, it takes the value `σ` at `g`.
- `mem_of_inv_mul_mem`, `apply_inv_mul_eq_one`, `inv_mul_self_mem`: a subgroup containing `a` and
  `a⁻¹ b` contains `b`; a homomorphism with the same value at `a` and `b` is trivial at `a⁻¹ b`;
  every subgroup contains `a⁻¹ a`. They are stated for abstract groups so that the proofs below
  apply them without unfolding the concrete automorphism groups.

## Covers and kernels (section `Retraction`)

- `gmLocalMonodromy_eq_autTransport`: `ρ σ = autTransport Ft Fs Φe ce (ψ σ)` (by `rfl`).
- `coverKernel_tame_le_specialCover`: `N ≤ S`, since special covers are tame at `e.opposite`.
- `coverKernel_tame_le_gmGeometricSubgroup`: `N ≤ G_geom`, from `N ≤ S` and `S ≤ G_geom`. The
  latter is `coverKernel_specialCover_le_gmGeometricSubgroup` of
  `Langlands.Correspondence.Laumon.ConstantCovers`: the constant covers `𝔾_m ×_k Q` are special.
- `isTameCoverAt_opposite_of_forall`: a cover on whose fibre `N` acts trivially is tame at
  `e.opposite`. An isomorphism of fibre functors `fiber (gmEndPoint k e.opposite) ≅ Ft`
  (`fiberFunctorIsoExists`) transports local monodromy at `e.opposite` into `Aut Ft`
  (`autTransport` along the identity functor); wild inertia lands in `N`.
- `gmGeometricSubgroup_normal` (instance): `G_geom` is normal, as a kernel.

## The core of the geometric uniqueness lemma

`mem_of_mem_coverKernel_specialCover`: let `A ≤ G_geom` be open and contain `G_geom ∩ N`, and
`Q ≤ G_geom` with `g ^ m ∈ Q` for all `g` (`m` prime to `p`) such that every conjugate in
`Aut Ft` of `g ^ p ^ j` lies in `A` for `g ∈ Q`. Then `G_geom ∩ S ⊆ A`.

Take `W` from `exists_open_normal_normalCore_le`. It contains `N`, which is normal and contained
in `A`, hence in the normal core of `A`. Let `Y` be a cover whose action kernel is exactly `W`
(`exists_obj_smul_eq_self_iff_mem`). `Y` is tame at `e.opposite` by
`isTameCoverAt_opposite_of_forall`. The conjugates of the `g ^ p ^ j` (`g ∈ Q`) lie in the normal
core of `A`, hence in `W`, and act trivially on the fibre of `Y`. So
`subsingleton_sylow_map_of_forall_pow_mem` shows that the geometric monodromy group of `Y` has a
unique Sylow `p`-subgroup. Thus `Y` is special, an element `x ∈ S` acts trivially on it, so
`x ∈ W`, and `x ∈ A` for `x ∈ G_geom`.

## The special retraction

`specialCoverRestriction k e` is `(specialCover k e).ι ⋙ Φe`. `specialCover_isEquivalence`
derives `IsEquivalence` for it from the two clauses of `SpecialCoverEquivalenceStatement`
(faithful and full from bijectivity on morphisms, essentially surjective from the second clause).
Under this instance:

- `specialRetraction k e = ψ⁻¹ ∘ autRetraction Ft Fs Φe ce (specialCover k e)`, using the
  continuous isomorphism `fieldGaloisContinuousMulEquiv`.
- `specialRetraction_eq_iff`: `specialRetraction k e g = σ` exactly when `g` and `ρ σ` have the
  same components at all special covers (`autRetraction_eq_iff`).
- `specialRetraction_gmLocalMonodromy` (retraction of `ρ`), `continuous_specialRetraction`,
  `specialRetraction_eq_one_iff` and `ker_specialRetraction` (the kernel is `S`).
- `specialRetraction_mem_fixingSubgroup`: `G_geom` maps into `I`. For `g ∈ G_geom` and
  `σ = specialRetraction k e g`, the element `g⁻¹ ρ σ` lies in the kernel `S` of the special
  retraction (`apply_inv_mul_eq_one`), and `S ≤ G_geom`
  (`coverKernel_specialCover_le_gmGeometricSubgroup`), so `ρ σ ∈ G_geom` (`mem_of_inv_mul_mem`).
  Then `σ ∈ I` by `mem_fixingSubgroup_of_mem_gmGeometricSubgroup` of
  `Langlands.Correspondence.Laumon.TamePuncturedLineReduction`, applied to the geometric element
  `ρ σ` itself: its hypothesis asks that `(ρ σ)⁻¹ ρ σ = 1` act trivially on the covers tame at
  both ends (`inv_mul_self_mem`).
- `isKatzGabberRetraction_specialRetraction`: the four conditions of `IsKatzGabberRetraction`
  (the tame kernel `N ≤ S` is killed).
- `eq_one_of_gmLocalMonodromy_mem` (clause 1): if `ρ σ ∈ N ≤ S` then
  `σ = specialRetraction k e (ρ σ) = 1`.

## Inertia exponents

`exists_inertia_exponents`: for a cover `X` of the punctured end there are `P ≤ Gal(Ω/K)`, `m`
prime to `p` and `j` with `y ^ m ∈ P` for `y ∈ I` and `ψ (y ^ p ^ j)` acting trivially on `Fs X`
for `y ∈ P`. Let `E` be a special cover with `Φe E ≅ X` (essential surjectivity). Inertia maps
into `G_geom` (`gmLocalMonodromy_mem_gmGeometricSubgroup_of_mem_fixingSubgroup` of
`Langlands.Correspondence.Laumon.TameCoverFibres`), and the geometric monodromy group of `E` has
a unique Sylow `p`-subgroup. `exists_pow_mem_of_subsingleton_sylow_map` gives `P`, `m`, `j` with
`ρ (y ^ p ^ j)` trivial on `Ft E`. By `autTransport_smul_eq_self_iff` this means `ψ (y ^ p ^ j)` is
trivial on `Fs (Φe E)`, hence on `Fs X` (`forall_smul_eq_self_iff_of_iso`). This takes the place
of the fact used in Katz's proof of Corollary (1.4.10), p. 83, that the geometric local group
`π₁(Spec K^sep((T⁻¹)))` has a unique `p`-Sylow subgroup; here the exponents come from the special
cover `E` itself.

## The geometric uniqueness lemma

`eq_one_of_mem_coverKernel_specialCover`: a continuous `φ : G_geom →* Gal(Ω/K)` with values in
`I` and trivial on `G_geom ∩ N` is trivial on `G_geom ∩ S`. Since `ψ` is injective and an
automorphism of `Fs` acting trivially on every fibre is `1` (`eq_one_of_forall_smul_eq_self`),
it suffices that `ψ (φ x)` acts trivially on `Fs X` for every cover `X`
(`smul_eq_of_mem_coverKernel_specialCover`). For fixed `X` take `P`, `m`, `j` from
`exists_inertia_exponents`, let `A₀ ≤ G_geom` be the open subgroup of `g` with `ψ (φ g)` trivial on
`Fs X`, and `Q₀ = ⨅_b (φ ∘ conj_b)⁻¹ P` over `b ∈ Aut Ft` (conjugation preserves `G_geom`). Then
`g ^ m ∈ Q₀` for all `g` (as `φ` takes values in `I`), and for `g ∈ Q₀` every conjugate of
`g ^ p ^ j` lies in `A₀`. `mem_of_mem_coverKernel_specialCover` gives `x ∈ A₀`.
`eq_one_of_mem_coverKernel_specialCover_inertia` is the same statement for homomorphisms into
the subgroup `I`.

## Uniqueness and the remaining clauses

- `eq_specialRetraction_of_isKatzGabberRetraction` (clause 2, uniqueness): for a Katz–Gabber
  retraction `r` and `g`, with `σ = specialRetraction k e g`, the element `(ρ σ)⁻¹ g` lies in
  `S ≤ G_geom`. The geometric uniqueness lemma applied to the restriction of `r` to `G_geom` gives
  `r ((ρ σ)⁻¹ g) = 1`, so `r g = r (ρ σ) = σ`.
- `eq_specialRetraction_of_geometric` (clause 4): for `r' : G_geom →* I` as in the statement and
  `g ∈ G_geom`, `σ = specialRetraction k e g` lies in `I`, so `ρ σ ∈ G_geom`. Also
  `(ρ σ)⁻¹ g ∈ S` (`MonoidHom.eq_iff`), the lemma kills `r'` there, and
  `coe_apply_eq_of_apply_inv_mul` gives `r' g = σ`.
- `katzGabberRetractionStatement_of_specialCoverEquivalence` assembles the clauses: clause 1,
  existence and uniqueness, and for any Katz–Gabber retraction (equal to the special one) the
  kernel `S` (`ker_specialRetraction`, clause 3) and clause 4.
