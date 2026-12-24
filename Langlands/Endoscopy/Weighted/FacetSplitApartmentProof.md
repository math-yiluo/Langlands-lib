# The fixed apartment of an inherited chart: proof of `SplitApartmentStatement`

This module proves `Facet.SplitApartmentStatement` (module `FacetSplitApartment`) as the theorem
`Facet.splitApartmentStatement`. For inherited data `Y` and a metric that is invariant in the
sense of `Transport.Invariant`, the special base point of `Y` gives a maximal split torus of the
chart group whose real cocharacter space is the fixed apartment `t.flat e ∅`, with all the
fields of `Inherited.SplitApartment`. Through `rootSet_of_splitApartment` the theorem gives
`RootSetStatement`.

The mathematics is the standard comparison of the relative Weyl group with the absolute one
(Borel–Tits, *Groupes réductifs*, Publ. Math. IHÉS 27 (1965), §5; Borel, *Linear algebraic
groups*, 2nd ed., §21.2). An element of the normalizer of a maximal `F`-split torus `A`
normalizes, after a correction by the centralizer of `A`, a maximal torus containing `A`. So it
acts on the real cocharacters of `A` through the absolute Weyl group, which preserves a
Weyl-invariant metric. Here this is written in the coordinates of the Library's tame charts.

## The new part: the normalizer acts through the Levi Weyl group

Fix a tame chart `C` with roots `R` and a maximal split torus `a : T ⟶ C.G` over `F` whose
geometric points lie in the embedded chart torus (hypotheses `ha`, `hs`, the first two clauses
of `Chart.Special`). Write `K` for the separable closure of `F`.

- `Chart.groupHom_cancel`: a homomorphism `j` into a group scheme whose underlying morphism of
  schemes is a monomorphism can be cancelled on the right among homomorphisms of commutative
  group schemes. The proof follows `IsNormalizingPoint.unique`.
- `Chart.isNormalizingPoint_inclusion`: the chart torus `C.torusIncl` is the inclusion of the
  split pinning `C.p` followed by conjugation by the chart conjugator `g = sectionOver K C.g`.
  If `m` normalizes `C.torusIncl` through `φ`, then `g⁻¹ * (m * g)` normalizes the inclusion of
  the pinning through the same `φ`. The proof expands the inner automorphisms with
  `innerIso_mul_hom` and `innerIso_inv_hom`.
- `Chart.exists_leviWeyl_restrict`: if a rational point `n` normalizes `a` through `σ : T ≅ T`,
  then some `b ∈ leviWeyl D R` satisfies `C.restrict ha hs (b χ) = σ.inv ≫ C.restrict ha hs χ`
  for every character `χ` of `D.X`. The proof works over `K`.
  1. The base change of `n` normalizes the base change of `a` through the base change `σ_K` of
     `σ` (`IsNormalizingPoint.baseChangeBasePoint`). The base change of `a` is the torus
     factor `f = C.torusFactor ha hs` followed by `C.torusIncl` (`Chart.torusFactorHom_comp`).
  2. Both `C.torusIncl` and its conjugate by `n_K` are maximal split tori of the base-changed
     chart group (`Chart.isMaximalSplitTorus_torusIncl`, `IsMaximalSplitTorus.comp_iso`). Both
     contain the base change of `a`, through `f` and `σ_K⁻¹ ≫ f`. By
     `exists_centralizing_conj_of_isMaximalSplitTorus` there are a point `z` and an
     automorphism `φ` of the chart torus such that conjugation by `z` carries the second torus
     to the first through `φ` and fixes the base change of `a`.
  3. Then `z * n_K` normalizes `C.torusIncl` through `φ`. Comparing the two expressions for the
     base change of `a` followed by conjugation by `z * n_K`, and cancelling `C.torusIncl`
     (a monomorphism, since it is a closed subgroup), gives `f ≫ φ = σ_K ≫ f`, hence
     `f ≫ φ⁻¹ = σ_K⁻¹ ≫ f`.
  4. By `Chart.isNormalizingPoint_inclusion` and
     `StarActionIndependence.exists_weyl_of_isNormalizingPoint`, some `w` in the Weyl group of
     the root datum of the pinning acts on characters by `χ ↦ φ⁻¹ ≫ χ`. By
     `LeviCoordinates.weyl_image`, the Weyl group of the pinning is the image of
     `leviWeyl D R` under conjugation by the Levi coordinates `C.L`. So some `b ∈ leviWeyl D R`
     satisfies `C.L.weight (b χ) = φ⁻¹ ≫ C.L.weight χ`.
  5. The base change of `C.restrict ha hs χ` is `f ≫ C.L.weight χ` (`Chart.baseChange_restrict`).
     With step 3 and `characterLattice.baseChange_precomp`, the base changes of both sides of
     the claim agree, and base change of characters is injective
     (`characterLattice.baseChange_injective`).
- `Chart.exists_leviWeyl_direction`: for `n` in the normalizer points of `a`, some
  `b ∈ leviWeyl D R` satisfies
  `C.direction ha hs (RealTorusSpace.normalizerAction a n v) =
  LinearEquiv.congrLeft ℝ ℝ (b.baseChange ℤ ℚ _ _) (C.direction ha hs v)` for every real
  cocharacter `v` of `T`. The real cocharacters of `D` agree on the rationalized characters
  (`realCocharacters_ext`). At `ratMap D.X χ`, the right side is the value of `C.direction ha hs v`
  at `ratMap D.X (b⁻¹ χ)`, that is `eval (restrict (b⁻¹ χ)) v` (`Chart.direction_ratMap`). The
  left side is `eval (restrict χ) (σ_* v)` with `σ = normalizingAut a n`. Since
  `restrict χ = σ.inv ≫ restrict (b⁻¹ χ)` by `Chart.exists_leviWeyl_restrict`, the two agree by
  `RealTorusSpace.eval_aut`.
- `Chart.flatEquiv_normalizerAction`: if `t.Invariant e`, the rational normalizer of `a` acts
  isometrically through `Chart.flatEquiv ha hs ht e hex`. The vector `flatEquiv v` is
  `e.symm (C.direction ha hs v)`. By the previous lemma the direction of `n · v` is the image of
  the direction of `v` under some `b ∈ leviWeyl D R`, and the field `Transport.Invariant.weyl`
  says that this image has the same norm.

## Assembly

`splitApartmentStatement` proves `SplitApartmentStatement`. Given `t.Invariant e` and inherited
data `Y`, it takes the torus `a : T ⟶ Y.C.G` and the clauses `ha`, `hs` of `Y.base.special`.
The hypothesis `hex` of `Chart.flatEquiv` is `Chart.Realizes.exists_inApartment` (module
`FacetApartmentDescent`) applied to `Y.realizes`. The fields of `Inherited.SplitApartment` are:

- `torus := T`, `incl := a`, `maximal := ha`, `restrict := Y.C.restrict ha hs`;
- `emb := Y.C.flatEquiv ha hs Y.realizes e hex` and `pairing := Y.C.flatEquiv_pairing ...`
  (module `FacetSplitFlat`);
- `roots := Y.C.mem_relativeRoots_iff ha hs` and `apartment := Y.C.inApartment_restrict ha hs`
  (module `FacetSplitTorusFactor`);
- `isometry := Y.C.flatEquiv_normalizerAction ...` (this module).

The normalizer clause of `Chart.Special` is not used.
