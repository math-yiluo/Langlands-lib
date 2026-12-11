import Langlands.Covering.KazhdanPatterson.KPFiniteWhittakerContinuationStatement
import Langlands.Covering.KazhdanPatterson.KPPlaceSetJacquetFactorization
import Langlands.Covering.KazhdanPatterson.KPIntertwiningPlaceSplit

/-!
# Complex splittings of the number field cover

Let `K` be a number field, `D` the data of a restricted product cover of `GL_r(𝔸_K)` and `j` a
family of homomorphic sections `j v : GL_r(ℂ) → G̃_v` of the local covers at the complex places
(`IsKPComplexPlaceSplitting`). This module relates `kpAdelicComplexLift D j` to the families of
local cover elements:

* `kpComplexLiftFamily D j x` is the family with components `j v (x v)` at the complex places and
  `1` at the finite places; its image under `D.coverMap` is `kpAdelicComplexLift D j x`;
* for every family `y`, the image of its restriction to the archimedean places is a central element
  times `kpAdelicComplexLift D j` of the complex coordinates of the components of `y`
  (`coverMap_restrictIn_kpArchimedeanPlaces`), and the image of its restriction to the finite places
  lies in `kpFiniteAdelicCover D`;
* the canonical local lift of the upper unitriangular group at a complex place is the restriction
  of `j v` (`kpLocalUpperUnipotentLift_inr_apply`), since both are homomorphic lifts of a
  group in which every element is an `n`-th power.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (inl projection)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u w

section Places

variable {K : Type u} [Field K] [NumberField K]

@[simp]
theorem inr_mem_kpArchimedeanPlaces (v : NumberField.InfinitePlace K) :
    (Sum.inr v : KTheory.NumberFieldPlace K) ∈ kpArchimedeanPlaces K :=
  ⟨v, rfl⟩

@[simp]
theorem inl_notMem_kpArchimedeanPlaces (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    (Sum.inl v : KTheory.NumberFieldPlace K) ∉ kpArchimedeanPlaces K := by
  rintro ⟨w, hw⟩
  exact Sum.inr_ne_inl hw

end Places

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "V" => KTheory.NumberFieldPlace K
local notation "p" => kpNumberFieldAdelicProjection D

section Family

variable (j : KPComplexPlaceLiftFamily D)

/-- The components `j v (x v)` at the complex places and `1` at the finite places. -/
def kpComplexLiftComponent (x : NumberField.InfinitePlace K → GeneralLinear r ℂ) :
    ∀ i : V, (D.localCocycle i).Extension
  | .inl _ => 1
  | .inr v => j v (x v)

/-- The family of local cover elements with the components `j v (x v)` at the complex places and
`1` at the finite places. -/
def kpComplexLiftFamily : (NumberField.InfinitePlace K → GeneralLinear r ℂ) →* D.RestrictedLocalCovers where
  toFun x := ⟨kpComplexLiftComponent D j x, by
    refine Filter.eventually_cofinite.mpr ((Set.finite_range (Sum.inr :
      NumberField.InfinitePlace K → V)).subset ?_)
    rintro (v | v) hv
    · exact (hv (one_mem _)).elim
    · exact ⟨v, rfl⟩⟩
  map_one' := by
    apply RestrictedProduct.ext
    rintro (v | v)
    · rfl
    · exact map_one (j v)
  map_mul' x y := by
    apply RestrictedProduct.ext
    rintro (v | v)
    · exact (one_mul 1).symm
    · exact map_mul (j v) (x v) (y v)

omit [NeZero n] in
@[simp]
theorem kpComplexLiftFamily_inl (x : NumberField.InfinitePlace K → GeneralLinear r ℂ) (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :
    kpComplexLiftFamily D j x (.inl v) = 1 :=
  rfl

omit [NeZero n] in
@[simp]
theorem kpComplexLiftFamily_inr (x : NumberField.InfinitePlace K → GeneralLinear r ℂ) (v : NumberField.InfinitePlace K) :
    kpComplexLiftFamily D j x (.inr v) = j v (x v) :=
  rfl

omit [NeZero n] in
/-- `kpAdelicComplexLift D j` is the image of the family `kpComplexLiftFamily D j`. -/
theorem coverMap_kpComplexLiftFamily :
    D.coverMap.comp (kpComplexLiftFamily D j) = kpAdelicComplexLift D j := by
  classical
  refine MonoidHom.pi_ext fun v y => ?_
  rw [kpAdelicComplexLift, MonoidHom.noncommPiCoprod_mulSingle, MonoidHom.comp_apply,
    MonoidHom.comp_apply, RestrictedProductCocycleData.localEmbedding, MonoidHom.comp_apply]
  congr 1
  apply RestrictedProduct.ext
  rintro (w | w)
  · rw [kpComplexLiftFamily_inl]
    simp [RestrictedProduct.mulSingleMonoidHom]
  · rw [kpComplexLiftFamily_inr]
    by_cases hw : w = v
    · subst w
      simp [RestrictedProduct.mulSingleMonoidHom]
    · have hw' : (Sum.inr w : V) ≠ Sum.inr v := fun h => hw (Sum.inr_injective h)
      simp [RestrictedProduct.mulSingleMonoidHom, hw, hw']

omit [NeZero n] in
theorem coverMap_kpComplexLiftFamily_apply (x : NumberField.InfinitePlace K → GeneralLinear r ℂ) :
    D.coverMap (kpComplexLiftFamily D j x) = kpAdelicComplexLift D j x :=
  DFunLike.congr_fun (coverMap_kpComplexLiftFamily D j) x

end Family

section Finite

/-- An element of the cover lies in `kpFiniteAdelicCover D` when the archimedean components of its
projection are trivial. -/
theorem mem_kpFiniteAdelicCover_of_eval {g : D.cocycle.Extension}
    (hg : ∀ v : NumberField.InfinitePlace K, kpAdelicGLEval r (.inr v) (p g) = 1) :
    g ∈ kpFiniteAdelicCover D := by
  change AdelicGL.infinite K r (p g) = 1
  apply Units.ext
  ext i k
  refine funext fun v => ?_
  have h := congrArg (fun m : GeneralLinear r (KTheory.placeCompletion K (.inr v)) =>
    (m : Matrix (Fin r) (Fin r) (KTheory.placeCompletion K (.inr v))) i k) (hg v)
  simp only [kpAdelicGLEval_apply_val] at h
  by_cases hik : i = k
  · subst hik
    simp only [Units.val_one, Matrix.one_apply_eq] at h ⊢
    exact h
  · simp only [Units.val_one, Matrix.one_apply_ne hik] at h ⊢
    exact h

/-- The image of a family which is trivial at the archimedean places lies in
`kpFiniteAdelicCover D`. -/
theorem coverMap_restrictIn_compl_mem_kpFiniteAdelicCover (x : D.RestrictedLocalCovers) :
    D.coverMap (D.restrictIn (kpArchimedeanPlaces K)ᶜ x) ∈ kpFiniteAdelicCover D := by
  apply mem_kpFiniteAdelicCover_of_eval
  intro v
  rw [kpAdelicGLEval_projection_coverMap, RestrictedProductCocycleData.restrictIn_apply_of_notMem
    x (Set.notMem_compl_iff.mpr (inr_mem_kpArchimedeanPlaces v))]
  rfl

theorem inl_mem_kpFiniteAdelicCover (a : A) : inl D.cocycle a ∈ kpFiniteAdelicCover D := by
  apply mem_kpFiniteAdelicCover_of_eval
  intro v
  rw [kpNumberFieldAdelicProjection_inl, map_one]

end Finite

section Defect

variable [IsTotallyComplex K] (j : KPComplexPlaceLiftFamily D)

/-- The complex coordinates of the archimedean components of a family of local cover elements. -/
def kpComplexCoordinates (y : D.RestrictedLocalCovers) (v : NumberField.InfinitePlace K) :
    GeneralLinear r ℂ :=
  kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
    (projection (D.localCocycle (.inr v)) (y (.inr v)))

/-- The central defect at the complex place `v` between the component `y (.inr v)` and the
splitting `j v` of its complex coordinate. -/
def kpComplexDefect (y : D.RestrictedLocalCovers) (v : NumberField.InfinitePlace K) : A :=
  (y (.inr v) * (j v (kpComplexCoordinates D y v))⁻¹).left

variable {D j}

omit [NeZero n] in
/-- The splitting of the complex coordinate of a component has the same projection as the
component. -/
theorem projection_kpComplexSplitting
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (y : D.RestrictedLocalCovers) (v : NumberField.InfinitePlace K) :
    projection (D.localCocycle (.inr v)) (j v (kpComplexCoordinates D y v)) =
      projection (D.localCocycle (.inr v)) (y (.inr v)) :=
  (kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r).injective (hsec v _)

omit [NeZero n] in
/-- The archimedean component of a family is its central defect times the splitting of its
complex coordinate. -/
theorem inl_kpComplexDefect_mul
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (y : D.RestrictedLocalCovers) (v : NumberField.InfinitePlace K) :
    inl (D.localCocycle (.inr v)) (kpComplexDefect D j y v) * j v (kpComplexCoordinates D y v) =
      y (.inr v) := by
  have hright : (y (.inr v) * (j v (kpComplexCoordinates D y v))⁻¹).right = 1 := by
    change projection _ (y (.inr v) * (j v (kpComplexCoordinates D y v))⁻¹) = 1
    rw [map_mul, map_inv, projection_kpComplexSplitting hsec, mul_inv_cancel]
  have h : inl (D.localCocycle (.inr v)) (kpComplexDefect D j y v) =
      y (.inr v) * (j v (kpComplexCoordinates D y v))⁻¹ :=
    NormalizedTwoCocycle.Extension.ext rfl hright.symm
  rw [h, inv_mul_cancel_right]

omit [NeZero n] in
/-- The image of the restriction of a family to the archimedean places is a central element times
`kpAdelicComplexLift D j` of the complex coordinates of the family. -/
theorem coverMap_restrictIn_kpArchimedeanPlaces
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (y : D.RestrictedLocalCovers) :
    D.coverMap (D.restrictIn (kpArchimedeanPlaces K) y) =
      inl D.cocycle (∏ v, kpComplexDefect D j y v) *
        kpAdelicComplexLift D j (kpComplexCoordinates D y) := by
  classical
  set τ := kpComplexCoordinates D y
  set w := D.restrictIn (kpArchimedeanPlaces K) y * (kpComplexLiftFamily D j τ)⁻¹ with hw_def
  have hw : D.restrictIn (kpArchimedeanPlaces K) y = w * kpComplexLiftFamily D j τ :=
    (inv_mul_cancel_right _ _).symm
  have hw_inl : ∀ u : IsDedekindDomain.HeightOneSpectrum (𝓞 K), w (.inl u) = 1 := by
    intro u
    change D.restrictIn _ y (.inl u) * (kpComplexLiftFamily D j τ (.inl u))⁻¹ = 1
    rw [RestrictedProductCocycleData.restrictIn_apply_of_notMem _
      (inl_notMem_kpArchimedeanPlaces u), kpComplexLiftFamily_inl, inv_one, mul_one]
  have hw_inr : ∀ v, w (.inr v) = y (.inr v) * (j v (τ v))⁻¹ := by
    intro v
    change D.restrictIn _ y (.inr v) * (kpComplexLiftFamily D j τ (.inr v))⁻¹ = _
    rw [RestrictedProductCocycleData.restrictIn_apply_of_mem _ (inr_mem_kpArchimedeanPlaces v),
      kpComplexLiftFamily_inr]
  have hw_right : ∀ i, (w i).right = 1 := by
    rintro (u | v)
    · rw [hw_inl]
      rfl
    · rw [hw_inr]
      change projection _ (y (.inr v) * (j v (τ v))⁻¹) = 1
      rw [map_mul, map_inv, projection_kpComplexSplitting hsec, mul_inv_cancel]
  rw [hw, map_mul, coverMap_kpComplexLiftFamily_apply]
  congr 1
  apply NormalizedTwoCocycle.Extension.ext
  · rw [RestrictedProductCocycleData.coverMap_left, NormalizedTwoCocycle.Extension.inl_left,
      finprod_eq_prod_of_mulSupport_subset (s := Finset.univ.map Function.Embedding.inr)]
    · rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun v _ => ?_
      rw [Function.Embedding.inr_apply, hw_inr]
      rfl
    · rintro (u | v) hu
      · exact (hu (show (w (.inl u)).left = 1 by rw [hw_inl]; rfl)).elim
      · simp
  · apply RestrictedProduct.ext
    intro i
    rw [RestrictedProductCocycleData.coverMap_right_apply, hw_right]
    rfl

end Defect

section UnipotentLift

variable [IsTotallyComplex K] {j : KPComplexPlaceLiftFamily D}

local instance kpPlaceCompletionCharZero (v : V) : CharZero (KTheory.placeCompletion K v) :=
  charZero_of_injective_algebraMap (algebraMap K (KTheory.placeCompletion K v)).injective

/-- At a complex place, the canonical lift of the upper unitriangular group to the local cover is
the restriction of any homomorphic section `j v`: both are homomorphic lifts of the projection on a
group in which every element is an `n`-th power, and such a lift is unique. -/
theorem kpLocalUpperUnipotentLift_inr_apply (hA : ∀ a : A, a ^ n = 1)
    (hsec : ∀ v g, kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r
      (projection (D.localCocycle (.inr v)) (j v g)) = g)
    (v : NumberField.InfinitePlace K)
    (u : upperUnipotent r (KTheory.placeCompletion K (.inr v))) :
    kpLocalUpperUnipotentLift D hA (.inr v) u =
      j v (kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r u) := by
  let s : upperUnipotent r (KTheory.placeCompletion K (.inr v)) →*
      (D.localCocycle (.inr v)).Extension :=
    (j v).comp ((kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r).toMonoidHom.comp
      (upperUnipotent r (KTheory.placeCompletion K (.inr v))).subtype)
  have hs : ∀ a, projection (D.localCocycle (.inr v)) (s a) = a.val := fun a =>
    (kpComplexPlaceLinearEquiv (IsTotallyComplex.isComplex v) r).injective (hsec v _)
  have h := (glUpperUnipotentSplitting n (Nat.cast_ne_zero.mpr (NeZero.ne n))
    (projection (D.localCocycle (.inr v)))
    (NormalizedTwoCocycle.Extension.projection_surjective _)
    (D.localCocycle (.inr v)).ker_projection_le_center
    ((D.localCocycle (.inr v)).ker_projection_pow n hA)).uniq ⟨s, hs⟩
  exact (DFunLike.congr_fun (congrArg Subtype.val h) u).symm

end UnipotentLift

end Langlands.KazhdanPatterson
