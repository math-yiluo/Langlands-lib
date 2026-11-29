import Langlands.BruhatTits.IntegralModels.RootDepthKernelNoHigher
import Langlands.GroupScheme.IntegralModel.SeparableDepthCongruence

/-! # Root-filtration models of roots without higher multiples and their congruence subgroups

For a relative root `a` none of whose multiples `n • a`, `n ≥ 2`, is a relative root, and every
real depth `r`, the root group `U_a` has a smooth model with geometrically connected fibres
whose integral points are `U_{a,x,r}` and whose `n`-th congruence subgroup is `U_{a,x,r+n}`
(KP Proposition C.5.1 for these roots). Every smooth model with integral points `U_{a,x,r}`
has the same congruence subgroups.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R] [Field K]
  [Algebra R K] [IsFractionRing R K] {G : GroupScheme (Spec (CommRingCat.of K))}

/-- Two smooth models with the same integral points have the same congruence subgroups,
when smooth model homomorphisms extend. -/
theorem congruenceSubgroupAt_eq_of_integralPoints_eq
    (hext : HasSmoothHomExtension (R := R) (L := K)) {M N : IntegralModel R K G}
    (hM : M.IsSmooth) (hN : N.IsSmooth) (h : M.integralPoints = N.integralPoints) (k : ℕ+) :
    M.congruenceSubgroupAt k = N.congruenceSubgroupAt k := by
  have hid : ∀ g : rationalPoints G, rationalPoints.map (𝟙 G) g = g := by
    intro g
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  obtain ⟨f⟩ := hext G G (𝟙 G) M N hM fun g hg => (hid g).symm ▸ h ▸ hg
  obtain ⟨f'⟩ := hext G G (𝟙 G) N M hN fun g hg => (hid g).symm ▸ h.symm ▸ hg
  apply le_antisymm
  · intro g hg
    simpa only [hid] using f.map_mem_congruenceSubgroupAt k hg
  · intro g hg
    simpa only [hid] using f'.map_mem_congruenceSubgroupAt k hg

end Langlands.GroupScheme.IntegralModel

namespace Langlands.BruhatTits.IntegralModels

section Core

variable (k L : Type u) [Field k] [Field L] [Algebra k L]
    [FiniteDimensional k L] [IsGalois k L]
    {S T : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [Smooth G.X.hom]
    [IsAffineHom T.toGrp.X.hom] [LocallyOfFiniteType T.toGrp.X.hom]
    [IsAffine T.toGrp.X.left] [IsAffine S.toGrp.X.left]
    (f : S ⟶ T) (j : T.toGrp ⟶ G)

attribute [local instance] rootsGaloisAction

/-- **Root-depth models with their congruence subgroups, for a root without higher
multiples.** In the setting of `specialFibreKernel_properties_of_rootOrbit`, for every
representative `q : U → G` of the root subgroup of `a` and every real depth `r`, there is a
smooth model of `U` with geometrically connected fibres whose integral points map onto
`U_{a,y,r}` and whose `n`-th congruence subgroup maps onto `U_{a,y,r+n}`. -/
theorem exists_rootModel_congruence_of_rootOrbit
    (v : Valuation k (WithZero (Multiplicative ℤ))) (hv : Function.Surjective v)
    (hH : HenselianLocalRing v.valuationSubring)
    {O : ValuationSubring k} (hO : v.valuationSubring = O)
    (hG : IsConnectedReductive G) (hj : IsMaximalTorus j) (hS : IsSplitTorus S.toGrp)
    {i : S.toGrp ⟶ G} [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i)
    (hit : CommGroupScheme.groupHom f ≫ j = i) (hjc : IsClosedSubgroup j)
    (hcent : (torusCentralizer i).IsRepresentedBy j)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k L)).obj T).toGrp)
    (hjL : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k L)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap k L)).map j))
    (D : KPApartmentData i (IntegerValuation.order v)) (C : CentralizerDatum i)
    (hD : IntegerValuation.IsOmegaCompatible v D C) (y : D.Apartment)
    (a : relativeRoots i) (hhigh : RelativeRoot.HasNoHigherRoots i a)
    (β : roots (T := (CommGroupScheme.baseChange (algebraBaseMap k L)).obj T)
      (G := (GroupScheme.baseChange (algebraBaseMap k L)).obj G)
      ((GroupScheme.baseChange (algebraBaseMap k L)).map j))
    (hβ : β ∈ rootRestrictionFiber k L j f a)
    (horbit : MulAction.orbit (L ≃ₐ[k] L) β = rootRestrictionFiber k L j f a)
    {U : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom U.X.hom] (q : U ⟶ G)
    (hq : (RelativeRoot.subgroup i a).IsRepresentedBy q) (r : ℝ) :
    ∃ M : IntegralModel O k U, M.IsSmooth ∧ M.HasGeometricallyConnectedFibres ∧
      M.integralPoints.map (rationalPoints.map q) = D.filtration y a r ∧
      ∀ n : ℕ+, (M.congruenceSubgroupAt n).map (rationalPoints.map q) =
        D.filtration y a (r + (n : ℕ)) := by
  subst hO
  subst hit
  classical
  let b := Module.finBasis k (rootOrbitField k L j β)
  let c := rootFieldDepthShift k L f j v hv hH hG hj hS hi hjc hcent hT hjL a.2 hhigh β hβ
    horbit D C hD y
  have hfil : ∀ t : ℝ, D.filtration y a t =
      additiveRootFiltration
        (FieldTheory.henselianSeparableAddValuation v hH (rootOrbitField k L j β))
        (rootFieldCoordinatesOfOrbit k L f j hG hj hS hcent hT a.2 hhigh β hβ horbit).equiv
        (t - c) := fun t =>
    filtration_eq_additiveRootFiltration_rootFieldDepthShift k L f j v hv hH hG hj hS hi hjc
      hcent hT hjL a.2 hhigh β hβ horbit D C hD y t
  have hpts : ∀ t : ℝ, (IntegralModel.rootFieldDepthModelOfOrbit k L f j hG hj hS hT a.2 hhigh
      β horbit hq b v hH hv (t - c)).integralPoints.map (rationalPoints.map q) =
        D.filtration y a t := fun t => by
    rw [IntegralModel.rootFieldDepthModelOfOrbit_integralPoints_map k L f j hG hj hS hT a.2
      hhigh β horbit hq b v hH hv hcent hβ (t - c), hfil t]
  refine ⟨IntegralModel.rootFieldDepthModelOfOrbit k L f j hG hj hS hT a.2 hhigh β horbit hq b
      v hH hv (r - c),
    IntegralModel.rootFieldDepthModelOfOrbit_isSmooth k L f j hG hj hS hT a.2 hhigh β horbit hq
      b v hH hv (r - c),
    IntegralModel.rootFieldDepthModelOfOrbit_hasGeometricallyConnectedFibres k L f j hG hj hS
      hT a.2 hhigh β horbit hq b v hH hv (r - c), hpts r, fun n => ?_⟩
  have hcong := IntegralModel.separableIsoDepthModel_congruenceSubgroupAt v hH
    (rootOrbitField k L j β) hv b
    (rootFieldVectorIsoOfOrbit k L f j hG hj hS hT a.2 hhigh β horbit hq b) (r - c) n
  change ((IntegralModel.rootFieldDepthModelOfOrbit k L f j hG hj hS hT a.2 hhigh β horbit hq b
      v hH hv (r - c)).congruenceSubgroupAt n) = (IntegralModel.rootFieldDepthModelOfOrbit k L f
      j hG hj hS hT a.2 hhigh β horbit hq b v hH hv (r - c + (n : ℕ))).integralPoints at hcong
  rw [hcong, show r - c + ((n : ℕ) : ℝ) = (r + ((n : ℕ) : ℝ)) - c by ring, hpts]

end Core

attribute [local instance] rootsGaloisAction

/-- **KP Proposition C.5.1 over `K = F^ur` for roots without higher multiples.** Let `C` be
maximal unramified building data, `x` an apartment point and `a` a relative root none of
whose multiples `n • a`, `n ≥ 2`, is a relative root. For every representative `q : U → G` of
the root subgroup of `a` and every real `r`, there is a smooth model of `U` over
`𝒪 = fixedFieldIntegers F` with geometrically connected fibres whose integral points map
onto `U_{a,x,r}` and whose `n`-th congruence subgroup maps onto `U_{a,x,r+n}`. -/
theorem exists_unramifiedRootModel_congruence_of_noHigherRoots
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
    [IsAffineHom G.X.hom] (C : MaximalUnramified.BuildingData F G)
    (x : C.Apartment) (a : relativeRoots C.i) (hhigh : RelativeRoot.HasNoHigherRoots C.i a)
    {U : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom U.X.hom]
    (q : U ⟶ G) (hq : (RelativeRoot.subgroup C.i a).IsRepresentedBy q) (r : ℝ) :
    ∃ M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) U,
      M.IsSmooth ∧ M.HasGeometricallyConnectedFibres ∧
      M.integralPoints.map (rationalPoints.map q) = C.apartment.filtration x a r ∧
      ∀ n : ℕ+, (M.congruenceSubgroupAt n).map (rationalPoints.map q) =
        C.apartment.filtration x a (r + (n : ℕ)) := by
  have hG := C.isConnectedReductive
  have hi := C.isMaximalSplitTorus
  have hQS := MaximalUnramified.isQuasiSplit F hG
  have : Smooth G.X.hom := hG.smooth
  have : LocallyOfFiniteType G.X.hom := inferInstance
  obtain ⟨Z, j, hj, hjc⟩ :=
    fieldCentralizerRepresentability (inertiaFixedField F) C.S G hi.1.1.isAffineHom C.i
  have hZ : IsTorus Z := isTorus_of_quasiSplit_torusCentralizer
    quasiSplitTorusCentralizerExistence maximalSplitTorusConjugacy hQS hi hj
  let T : CommGroupScheme (Spec (CommRingCat.of (inertiaFixedField F))) :=
    { Z with comm := hZ.isCommMonObj }
  let jT : T.toGrp ⟶ G := j
  let t : C.S ⟶ T := Additive.ofMul (torusCentralizerFactor C.i hj)
  have : IsAffineHom T.toGrp.X.hom := hjc.isAffineHom
  have : LocallyOfFiniteType T.toGrp.X.hom := hjc.locallyOfFiniteType
  have : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom T.toGrp.X.hom
  have : IsAffineHom C.S.toGrp.X.hom := hi.1.1.isAffineHom
  have : IsAffine C.S.toGrp.X.left := isAffine_of_isAffineHom C.S.toGrp.X.hom
  have hit : CommGroupScheme.groupHom t ≫ jT = C.i := torusCentralizerFactor_comp C.i hj
  have hself : torusCentralizer jT = SubgroupFunctor.range jT :=
    le_antisymm ((torusCentralizer_le_of_factor jT C.i (torusCentralizerFactor C.i hj)
      (torusCentralizerFactor_comp C.i hj)).trans hj.2.symm.le) (range_le_torusCentralizer jT)
  have hjm : IsMaximalTorus jT := isMaximalTorus_of_torusCentralizer_eq hZ hjc hself
  obtain ⟨L, _, _, _, _, hK⟩ := torusFiniteGaloisSplitting (inertiaFixedField F) Z hZ
  have hjK := isMaximalTorus_baseChange_of_torusCentralizer_eq L hZ hjc hself
  have : Algebra.IsAlgebraic (inertiaFixedField F) L :=
    Algebra.IsAlgebraic.of_finite (inertiaFixedField F) L
  obtain ⟨J, _, P, hP, -⟩ := rootDatumExistence L
    ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).obj G)
    (hG.baseChange_of_algebraicExtension (K := L))
    ((CommGroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).obj T) hK
    ((GroupScheme.baseChange (algebraBaseMap (inertiaFixedField F) L)).map jT) hjK
  have hmaxf : IsMaximalSplitTorus (CommGroupScheme.groupHom t ≫ jT) := hit ▸ hi
  have hcent' : (torusCentralizer (CommGroupScheme.groupHom t ≫ jT)).IsRepresentedBy jT :=
    hit ▸ hj
  have ha' : (a : characterLattice C.S) ∈ relativeRoots (CommGroupScheme.groupHom t ≫ jT) := by
    rw [hit]
    exact a.2
  have hne := rootRestrictionFiber_nonempty (inertiaFixedField F) L jT t hi.1.1 hK ⟨a, ha'⟩
  have horbit := rootOrbit_eq_restrictionFiber_of_torusCentralizer (inertiaFixedField F) L t jT
    hmaxf hjc hcent' hK hP a hne.some_mem
  exact exists_rootModel_congruence_of_rootOrbit (inertiaFixedField F) L t jT
    (MaximalUnramified.valuation F) (MaximalUnramified.valuation_surjective F)
    (MaximalUnramified.valuationSubring_isHenselian F) (MaximalUnramified.valuationSubring_eq F)
    hG hjm hi.1.1 hi hit hjc hj hK hjK C.apartment C.centralizer C.isOmegaCompatible x a hhigh
    hne.some hne.some_mem horbit q hq r

end Langlands.BruhatTits.IntegralModels
