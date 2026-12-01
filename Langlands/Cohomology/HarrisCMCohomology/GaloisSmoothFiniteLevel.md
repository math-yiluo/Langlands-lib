# Galois smoothness of geometric CM torsion cohomology from finite level

Lean module: `Langlands.Cohomology.HarrisCMCohomology.GaloisSmoothFiniteLevel`.

This module states and proves a conditional reduction:

```
(∀ fields k, l, schemes Y, s : Y ⟶ Spec k, coefficient rings S, ...,
    BaseChangeCohomologyFiniteLevelStatement (L := l) s S) →
  HarrisCMGaloisCohomologySmoothStatement ...
```

The proposition is `HarrisCMGaloisSmoothFiniteLevelReductionStatement`
(namespace `Langlands.Cohomology.HarrisCMCohomology`) and its proof is the
theorem `harrisCMGaloisSmoothFiniteLevelReduction`. The conclusion is exactly
`HarrisCMGaloisCohomologySmoothStatement` of
`Langlands.Cohomology.HarrisCMCohomology.Statement`, with the same binders and
the same universe parameters `wS` and `wR`. The premise is the finite-level
statement `BaseChangeCohomologyFiniteLevelStatement` of
`Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Statement`, for all of its
binders at the universe of schemes `0`. The premise stays an explicit
hypothesis: this module does not prove it, so it gives no unconditional proof
of the smoothness statement.

The module has two parts. The first, in the namespace
`Langlands.Cohomology.EtaleBaseChangeFiniteLevel`, holds general lemmas on
cohomology pullbacks for a scheme `X` over a field `K` and an extension
`L / K`; its main result `pullback_levelClass_eq` says that a class of
`X_L` coming from a finite level `X_E` is fixed by every endomorphism of
`X_L` over `X` and over `X_E`. The second part applies this to the
geometric CM levels.

## Notation

The notation is that of the page of
`Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Statement`:
`X_L = geometricScheme f` with first projection `π = geometricProjection f`,
`X_E = levelScheme f E` with first projection `u_E = levelProjection f E`,
the map `p_E = levelMap f E : X_L ⟶ X_E` with `p_E ≫ u_E = π`
(`levelMap_levelProjection`), and the canonical coefficient isomorphism
`levelCoefficientIso f R E A : p_E^* u_E^* A ≅ π^* A`. From
`Langlands.Geometry.EtaleInverseImage`: `inverseImage g R` is the inverse
image `g^*` of étale sheaves of `R`-modules, `inverseImageComp R a b :
a^* ⋙ b^* ≅ (b ≫ a)^*` and `inverseImageCongr R (e : a = a')` are its
comparison isomorphisms, and

```
projectionInverseImageIso R p q f e = inverseImageComp R p f ≪≫ inverseImageCongr R e
```

is the canonical isomorphism `f^* p^* ≅ q^*` for a commuting triangle
`e : f ≫ p = q`. `cohomologyPullbackWithCoefficients g R d α` is the
pullback `H^d(Y, F) ⟶ H^d(Z, g^* F)` followed by `H^d` of `α : g^* F ⟶ G`.

## Part 1: classes from a finite level

All schemes and the coefficient ring `R` live in one universe `u`.

- `EtaleInverseImage.inverseImageCongr_trans_app` in `EtaleCanonicalCoefficientDiagram` shows that the transports along `e : a = b` and
  `e' : b = c` compose to the transport along `e.trans e'`. Proof: substitute
  both equalities and simplify with `inverseImageCongr_refl`.
- `projectionInverseImageIso_coherence`: for morphisms `g : W ⟶ V`,
  `p : V ⟶ Z`, `u : Z ⟶ X`, `p' : W ⟶ Z`, `π : V ⟶ X`, `π' : W ⟶ X` with
  `e₁ : g ≫ p = p'`, `e₂ : p ≫ u = π`, `e₂' : p' ≫ u = π'` and
  `e₃ : g ≫ π = π'`, and a sheaf `A` on `X`,

  ```
  (inverseImageCongr R e₁).inv.app (u^* A) ≫ (inverseImageComp R p g).inv.app (u^* A) ≫
      g^*.map ((projectionInverseImageIso R u π p e₂).hom.app A) ≫
      (projectionInverseImageIso R π π' g e₃).hom.app A =
    (projectionInverseImageIso R u π' p' e₂').hom.app A.
  ```

  Apply `EtaleInverseImage.projectionInverseImageIso_comp` to the two triangles. The inverse composition and transport maps cancel against their forward maps.
- `cohomologyPullbackWithCoefficients_comp`: for `f : Z ⟶ X`, `g : V ⟶ Z`,
  `α : f^* F ⟶ G` and `β : g^* G ⟶ H`,

  ```
  cohomologyPullbackWithCoefficients f R q α ≫ cohomologyPullbackWithCoefficients g R q β =
    cohomologyPullbackWithCoefficients (g ≫ f) R q
      ((inverseImageComp R f g).inv.app F ≫ g^*.map α ≫ β).
  ```

  Proof: the composition law `cohomologyPullback_comp` of
  `Langlands.Geometry.EtaleDerivedSheafCoherence` and the naturality of
  `cohomologyPullback g R q` at `α`.
- `cohomologyPullbackWithCoefficients_congr`: for `e : f = f'`, pulling back
  along `f` with coefficient map `α` equals pulling back along `f'` with
  `(inverseImageCongr R e).inv.app F ≫ α`. Proof: substitute `e` and simplify.
- `pullback_levelClass_eq`: let `E` be an intermediate field of `L / K` and
  `g : X_L ⟶ X_L` with `eπ : g ≫ π = π` and `eE : g ≫ p_E = p_E`. For every
  sheaf `A` of `R`-modules on `X`, degree `d` and `c_E ∈ H^d(X_E, u_E^* A)`,
  let `c ∈ H^d(X_L, π^* A)` be the image of `c_E` under
  `cohomologyPullbackWithCoefficients p_E R d (levelCoefficientIso f R E A).hom`.
  Then
  `cohomologyPullbackWithCoefficients g R d ((projectionInverseImageIso R π π g eπ).hom.app A)`
  sends `c` to `c`. Proof: rewrite the composite of the two pullbacks with
  `cohomologyPullbackWithCoefficients_comp`, replace `g ≫ p_E` by `p_E` with
  `cohomologyPullbackWithCoefficients_congr` along `eE`, and identify the
  coefficient maps by `projectionInverseImageIso_coherence`
  (`levelCoefficientIso f R E A`, the composite of the components at `A` of
  `inverseImageComp R u_E p_E` and of the transport along
  `levelMap_levelProjection f E`, is definitionally the component at `A` of
  `projectionInverseImageIso R u_E π p_E (levelMap_levelProjection f E)`).
  The derived-category instances for `X_L`, `X_E` and `ModuleCat R` are
  arbitrary binders, with independent universes.

## Part 2: the reduction

The binders are those of `HarrisCMGaloisCohomologySmoothStatement`, copied
from `Langlands.Cohomology.HarrisCMCohomology.Statement`, including the
instances `[HasDerivedCategory.{wS} (ModuleSheaf X̄_U R)]` and
`[HasDerivedCategory.{wR} (ModuleCat.{0} R)]` with
`R = HarrisCoefficientIntegers K p`.

```lean
def HarrisCMGaloisSmoothFiniteLevelReductionStatement : Prop :=
  (∀ {k l : Type} [Field k] [Field l] [Algebra k l] {Y : Scheme.{0}}
      (s : Y ⟶ Spec (CommRingCat.of k)) (S : Type) [CommRing S] [Algebra.IsSeparable k l]
      [QuasiCompact s] [QuasiSeparated s]
      [HasDerivedCategory.{wS} (ModuleSheaf (geometricScheme (L := l) s) S)]
      [HasDerivedCategory.{wR} (ModuleCat.{0} S)],
      BaseChangeCohomologyFiniteLevelStatement (L := l) s S) →
    HarrisCMGaloisCohomologySmoothStatement D C preservation composition unitCoherence
      associativity comparison symmetry stability square universality dualityNaturality
      polarizationStability compatibility h htor q U ρ p m hm existence geometry hRigid
```

The premise is `BaseChangeCohomologyFiniteLevelStatement` at the universe
`u = 0` and with the derived-category universes `wL = wS`, `wR = wR`, for
every field extension, every quasi-compact quasi-separated scheme over the
smaller field and every coefficient ring. A proof of that statement for all
its binders, universe-polymorphic in `wL` and `wR`, supplies the premise.

### Implemented proof

Fix the degree `d`, the stage `r` and a class `v ∈ H^d(X̄_U, B_r)`, in the
notation of the page of `Langlands.Cohomology.HarrisCMCohomology.Statement`.

1. Let `s : X_U ⟶ Spec F` be the structure morphism
   `((representedCMOverTower ... chosen).obj U).hom` of the chosen level.
   `representedCMOverTower_projective` gives an `IsHProjective` witness for
   it, and `IsHProjective.isProper`
   (`Langlands.AlgebraicGeometry.ProjectiveSpace.BaseChange`) makes it
   proper, hence quasi-compact and quasi-separated by Mathlib's instances.
   `AlgebraicClosure F` is separable over `F` because `F` has characteristic
   zero (Mathlib's instances). By construction, `geometricScheme (L := F̄) s`
   is definitionally `X̄_U`, its first projection is `π`, and
   `π^* A_r = B_r`; the derived-category instance for `X̄_U` of the target
   serves for `geometricScheme s`.
2. The premise, applied with `k = F`, `l = F̄`, `S = R`, `A = A_r` and
   `c = v`, gives an intermediate field `E` of `F̄ / F` with `[E : F] < ∞`
   and a class `c_E ∈ H^d(X_E, u_E^* A_r)` whose image in `H^d(X̄_U, B_r)` is
   `v`.
3. The open subgroup is the fixing subgroup of `E`, open in the Krull
   topology by Mathlib's `IntermediateField.fixingSubgroup_isOpen` because
   `E / F` is finite.
4. Let `σ` fix `E` pointwise and `g_σ = (cmGeometricGaloisMap ... q σ).app U`.
   Then `g_σ ≫ p_E = p_E`, checked on the two components of the fiber
   product `X_E`: on the first, `g_σ ≫ π = π`
   (`cmGeometricGaloisMap_app_projection`); on the second, `g_σ` acts by
   `Spec σ` on the factor `Spec F̄` (`pullback.lift_snd`), and
   `Spec σ ≫ Spec(E → F̄) = Spec(E → F̄)` because `σ` restricts to the
   identity on `E` (`IntermediateField.mem_fixingSubgroup_iff`).
5. By `cmHarrisGeometricGaloisCohomologyAction_obj_ρ` and
   `cmHarrisGeometricCoefficientGaloisIso_hom_app`, the operator of `σ` on
   `H^d(X̄_U, B_r)` is
   `cohomologyPullbackWithCoefficients g_σ R d (Ψ_σ.hom.app A_r)`, where the
   coefficient isomorphism `Ψ_σ = inverseImageComp R π g_σ ≪≫ inverseImageCongr R _`
   of `Langlands.Shimura.PEL.HarrisTaylorCMGeometricGaloisCoefficients` is
   definitionally `projectionInverseImageIso R π π g_σ _`.
   `pullback_levelClass_eq`, with the instance `HasDerivedCategory.standard`
   for `X_E` that the premise uses, then gives that this operator fixes `v`.

## Provenance

This is the usual argument that the Galois action on the étale cohomology of
`X ×_F F̄` with discrete coefficients is smooth: every class is defined over a
finite extension `E` of `F` (the limit theorem, SGA 4, Exposé VII,
Corollaire 5.8, as stated and cited in
`Langlands.Cohomology.EtaleBaseChangeFiniteLevel.Statement`), and a class
defined over `E` is fixed by the automorphisms of `F̄` over `E`. The
composition with the Library's constructed CM Galois action is internal and
uses no further literature.

A proof of `BaseChangeCohomologyFiniteLevelStatement` requires the limit
theorem for étale cohomology over the projective system of the schemes `X_E`.
This module does not contain it.
