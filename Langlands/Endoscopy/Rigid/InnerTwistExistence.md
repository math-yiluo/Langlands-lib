# Existence of rigid inner twists with a prescribed class

This module proves the existence half of the classification of rigid inner twists in
T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016)
(source id `kaletha-rigid-inner-forms-2016`), §5.1 (printed pp. 590–595): every rigid
cocycle `c ∈ Z¹(u → W, Z → G)` is the cocycle of a rigid inner twist of `G` realized by
`Z`, and so every class of `H¹(u → W, Z → G)` is the class of a rigid inner twist. The
main theorems, in the namespace `Langlands.Endoscopy.Rigid`, are

```lean
theorem exists_rigidInnerTwist_of_cocycle {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsGalois F K] (W : UExtension F K)
    {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G} [Mono z.hom.hom]
    (hG : IsAffineHom G.X.hom) (hZ : IsAffineHom Z.X.hom) (hz : IsCentral z)
    (c : RigidCocycle W (G.affinePoints (CommAlgCat.of F K)) (pointSubgroup K z)) :
    ∃ t : RigidInnerTwist W G z, IsAffineHom t.target.X.hom ∧ t.cocycle = c

theorem exists_rigidInnerTwist_of_class {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsGalois F K] (W : UExtension F K)
    {G Z : GroupScheme (Spec (CommRingCat.of F))} {z : Z ⟶ G} [Mono z.hom.hom]
    (hG : IsAffineHom G.X.hom) (hZ : IsAffineHom Z.X.hom) (hz : IsCentral z)
    (x : SchemeRigidH1 W z) :
    ∃ t : RigidInnerTwist W G z, IsAffineHom t.target.X.hom ∧ t.cohomologyClass = x
```

The hypotheses are weaker than those of Kaletha's statement: `K/F` only needs to be
Galois (possibly infinite), `G` and `Z` only need to be affine, and `z` a central
monomorphism; neither reductivity nor finiteness of `Z` is used. The target of the twist
is affine. Connected reductivity of the target is added in
`Langlands.Endoscopy.Rigid.InnerTwistClassificationProof`. The proofs use only the
standard axioms `propext`, `Classical.choice` and `Quot.sound`.

The module imports `Langlands.Endoscopy.Rigid.InnerTwist` (rigid cocycles, rigid inner
twists), `Langlands.GroupScheme.Rational.FiniteGaloisProjectiveTwist` (descent of a
cochain whose defect is central over a finite Galois extension),
`Langlands.GroupScheme.GaloisCocycleFiniteRecovery` (descent of `Gal(K/E)`-fixed
`K`-points to `E`-points along a tower `F ⊆ E ⊆ K`, `relativeAlgebraicDescend`),
`Langlands.GroupScheme.GaloisCocycleRefinement` (the map `coverMap F E K` from the cover
`Spec K` to the cover `Spec E` and its compatibility `arrow_coverMap` with Galois
arrows) and
`Langlands.Cohomology.Profinite.OpenNormal` (locally constant functions on profinite
groups). It sets `backward.isDefEq.respectTransparency false`.

## Route

Kaletha constructs the inner form by descending through the adjoint group: the image of
`c` in `G_ad` is an ordinary cocycle. The Library has no adjoint quotient action to
twist by, so the proof works with `G` itself and a cochain that is a cocycle only up to
the centre.

1. `c` is locally constant on the profinite group `W`, so it is constant on the cosets
   `wU` of an open normal subgroup `U`. The image of `U` in `Γ = Gal(K/F)` is closed
   (compact image) and of finite index, hence open. It is therefore the fixing subgroup
   of a finite Galois subextension `E/F`.
2. The values `c(w)` are fixed by `Gal(K/E)`: for `v ∈ U`, `c(v) = 1` and
   `c(vw) = c(w · w⁻¹vw) = c(w)`, so the cocycle law gives `v • c(w) = c(w)`. They
   therefore descend to `E`-points.
3. For each `σ ∈ Gal(E/F)` choose a lift `w_σ ∈ W` and let `c̄(σ)` be the descended value
   `c(w_σ)`. Two elements of `W` with the same image in `Gal(E/F)` differ by an element
   of `U` and an element of `u`, so their values differ by a point of `Z`. Hence the
   coboundary defect `c̄(στ)⁻¹ c̄(σ) σ(c̄(τ))` is, after extension to `K`, a point of `Z`
   over `K`. Since `z` is a monomorphism, this point descends to a point of `Z` over
   `E`, and it is central since `z` is central.
4. `GaloisCocycle.exists_projectiveTwist` applied to `c̄` gives an affine `H` over `F`
   and isomorphisms `e` of `G` with `H` on the points of the cover `Spec E → Spec F`
   that change by conjugation by `c̄(σ)` along `σ`.
5. Restricting `e` along `Spec K → Spec E` gives a `LocalGroupIso G H (pointTest F K)`.
   Its twisting condition at `w` follows from the twisting law of step 4 for
   `σ = proj(w)|_E` and from the fact that `c(w)` and `c(w_σ)` differ by a central
   point, so conjugation by them agrees.

## Declarations

- `exists_openNormalSubgroup_mul_right`: a locally constant function on `W` is invariant
  under right translation by some open normal subgroup (from the Library's
  `ProfiniteCohomology.exists_openNormalSubgroup_pi_of_isLocallyConstant`).
- `isClosed_map_proj`, `isOpen_map_proj`: the image in `Gal(K/F)` of an open subgroup of
  `W` is closed and open.
- `exists_intermediateField_fixingSubgroup`: the image of an open normal subgroup of `W`
  is the fixing subgroup of a finite Galois subextension (infinite Galois theory,
  `InfiniteGalois.fixingSubgroup_fixedField`, `InfiniteGalois.isOpen_iff_finite`,
  `InfiniteGalois.normal_iff_isGalois`).
- `commute_of_mem_pointSubgroup`: the image of a `K`-point of `Z` commutes with all
  `K`-points of `G` when `z` is central.
- `exists_eq_affinePointsTarget`: an `E`-point of `G` whose extension to `K` comes from a
  `K`-point of `Z` itself comes from an `E`-point of `Z` (the `K`-point is
  `Gal(K/E)`-fixed because `z` is a monomorphism, then descends).
- `proj_smul_eq_of_mem`: step 2.
- `inv_mul_mem_pointSubgroup`: two elements of `W` with the same image in `Gal(E/F)` have
  values differing by a point of `Z` (uses `range_incl = ker proj` and the algebraic
  restriction of `c` to `u`).
- `liftW W E σ`: a chosen lift of `σ ∈ Gal(E/F)` to `W`; `restrictNormal_proj_liftW`
  says it lifts `σ`.
- `descendedValue c E hfix σ`: the descent to `E` of `c(liftW σ)`;
  `relativeExtend_descendedValue` and `coverMap_comp_descendedValue` recover `c(liftW σ)`.
- `descendedValue_defect`: step 3, in the form required by `exists_projectiveTwist`.
- `pullbackIso E e`: the restriction of a `LocalGroupIso` on the cover `Spec E → Spec F`
  to the cover `Spec K → Spec F` along `coverMap F E K`.
- `exists_rigidInnerTwist_of_cocycle`: steps 1–5.
- `exists_rigidInnerTwist_of_class`: passes to classes in `SchemeRigidH1 W z`
  (`Quotient.ind`).

## What is not proved

The module does not show that the target is connected reductive, nor that two rigid
inner twists with the same class are isomorphic; both are in
`Langlands.Endoscopy.Rigid.InnerTwistClassificationIff`.
