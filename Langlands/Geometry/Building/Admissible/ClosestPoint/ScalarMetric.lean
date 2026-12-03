import Langlands.Geometry.Building.Admissible.ScalarExtension
import Langlands.Geometry.Building.EnlargedSplitTorusTranslation
import Langlands.Geometry.Building.IntegerValuationRetractionDistance
import Langlands.Geometry.Metric.KPCompleteNPCGeodesicProof
import Langlands.Geometry.Metric.KPNearestPointProof
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # The metric image of a scalar extension -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry TensorProduct
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
open Langlands.GroupScheme.GaloisPointComparison Langlands.Geometry.Metric.KP

namespace Langlands.Geometry.Building

section Directions

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {S T : CommGroupScheme (Spec (CommRingCat.of k))}

local notation "b" => algebraBaseMap k ℓ

@[simp] theorem scalarExtensionDirection_tmul (s : S ⟶ T) (r : ℝ)
    (ν : cocharacterLattice S) :
    scalarExtensionDirection ℓ s (r ⊗ₜ[ℤ] ν) =
      r ⊗ₜ[ℤ] cocharacterLattice.baseChange b T (ν ≫ s) := by
  simp only [scalarExtensionDirection, LinearMap.comp_apply, cocharacterMapReal_tmul,
    LinearMap.baseChange_tmul]
  rfl

theorem scalarExtensionDirection_eq_splitCocharacterBaseChange
    (s : S ⟶ T) (hS : IsSplitTorus S.toGrp) (w : V S) :
    scalarExtensionDirection ℓ s w =
      cocharacterMapReal ((CommGroupScheme.baseChange b).map s)
        (splitCocharacterBaseChange (K := ℓ) S hS w) := by
  induction w using TensorProduct.inductionOn with
  | tmul r ν =>
    rw [scalarExtensionDirection_tmul, splitCocharacterBaseChange_tmul,
      cocharacterMapReal_tmul, cocharacterLattice.baseChange_comp]
  | add a d ha hd => simp only [map_add, ha, hd]

end Directions

section Metric

variable {k ℓ : Type u} [Field k] [Field ℓ] [Algebra k ℓ]
  {v : Valuation k (WithZero (Multiplicative ℤ))}
  {vℓ : Valuation ℓ (WithZero (Multiplicative ℤ))}
  {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))} {t : T.toGrp ⟶ G}
  (B : IntegerValuationBuildingData v G) {s : B.S ⟶ T}

local notation "b" => algebraBaseMap k ℓ
local notation "Gℓ" => baseChanged k ℓ G
local notation "Tℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) T
local notation "Sℓ" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange b) B.S
local notation "tℓ" => (CategoryTheory.Functor.map (GroupScheme.baseChange b) t : CommGroupScheme.toGrp Tℓ ⟶ Gℓ)
local notation "iℓ" => (CategoryTheory.Functor.map (GroupScheme.baseChange b) B.i : CommGroupScheme.toGrp Sℓ ⟶ Gℓ)

private instance : IsAffineHom (Gℓ).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom b)
  infer_instance

attribute [local instance] IntegerValuationBuildingData.rootDistanceFintype
  RootTranslationMetric.normedAddCommGroup RootTranslationMetric.normedSpace

/-- The root distance is the norm of the reduced displacement. -/
theorem KPApartmentData.rootDistance_eq_norm_vsub {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    [Mono i.hom.hom.left] [Fintype (relativeRoots i)] {ω : kˣ → ℝ}
    (D : KPApartmentData i ω) (x y : D.Apartment) :
    D.rootDistance x y = ‖(x -ᵥ y : TranslationSpace i)‖ := by
  rw [KPApartmentData.rootDistance, finsum_eq_sum_of_fintype,
    ← RootTranslationMetric.norm_sq i, Real.sqrt_sq (norm_nonneg _)]

/-- An affine chart carries a real cocharacter line to a line of constant speed. -/
theorem KPApartmentData.chart_line_dist {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    [Mono i.hom.hom.left] [Fintype (relativeRoots i)] {ω : kˣ → ℝ}
    (D : KPApartmentData i ω) [m : MetricSpace D.ReducedBuilding] (hm : D.IsRootDistanceMetric m)
    {Λ : Type*} [AddCommGroup Λ] (L : (ℝ ⊗[ℤ] Λ) →ₗ[ℝ] TranslationSpace i)
    (h : rationalPoints G) (a : D.Apartment) (w : ℝ ⊗[ℤ] Λ) (ν : Λ) :
    ∃ c ≥ 0, ∀ r s : ℝ,
      dist (h • D.apartmentMap (L (w + r ⊗ₜ[ℤ] ν) +ᵥ a))
        (h • D.apartmentMap (L (w + s ⊗ₜ[ℤ] ν) +ᵥ a)) = |r - s| * c := by
  refine ⟨‖L (1 ⊗ₜ[ℤ] ν)‖, norm_nonneg _, fun r s => ?_⟩
  have hsub : w + r ⊗ₜ[ℤ] ν - (w + s ⊗ₜ[ℤ] ν) = (r - s) • (1 ⊗ₜ[ℤ] ν) := by
    rw [add_sub_add_left_eq_sub, ← TensorProduct.sub_tmul, TensorProduct.smul_tmul',
      smul_eq_mul, mul_one]
  rw [hm, D.rootDistance_eq_norm_vsub, vsub_vadd_eq_vsub_sub, vadd_vsub,
    ← map_sub, hsub, map_smul, norm_smul, Real.norm_eq_abs]

/-- Relative-root restriction gives an injective affine chart map on reduced spaces. -/
theorem exists_injective_scalarExtensionLinearMap
    (h : CommGroupScheme.groupHom s ≫ t = B.i)
    (ht : IsMaximalSplitTorus (T := Tℓ) tℓ) {e : ℕ} (he : e ≠ 0) :
    ∃ L : TranslationSpace B.i →ₗ[ℝ] TranslationSpace (S := Tℓ) (G := Gℓ) tℓ,
      Function.Injective L ∧ ∀ w : V B.S,
        L ((rootAnnihilator B.i).mkQ w) =
          (rootAnnihilator (S := Tℓ) tℓ).mkQ ((e : ℝ) • scalarExtensionDirection ℓ s w) := by
  let := B.isConnectedReductive.smooth
  have hS := B.isMaximalSplitTorus.isSplitSubtorus.1
  let sℓ := (CommGroupScheme.baseChange b).map s
  have hcomp : CommGroupScheme.groupHom sℓ ≫ tℓ = iℓ := by
    change (GroupScheme.baseChange b).map (CommGroupScheme.groupHom s) ≫ tℓ = _
    rw [← Functor.map_comp, h]
  let L₁ := splitTranslationBaseChange (K := ℓ) hS B.i
  let L₂ := splitTorusTranslationMap (hS.baseChange b) ht.isSplitSubtorus.1 sℓ iℓ tℓ hcomp
  have hL₂ := splitTorusTranslationMap_injective (hS.baseChange b) ht.isSplitSubtorus.1
    sℓ iℓ tℓ hcomp
  have hscale : (e : ℝ) ≠ 0 := by exact_mod_cast he
  refine ⟨(e : ℝ) • L₂.comp L₁.toLinearMap, ?_, ?_⟩
  · intro x y h
    change (e : ℝ) • L₂ (L₁ x) = (e : ℝ) • L₂ (L₁ y) at h
    have h' : L₂ (L₁ x) = L₂ (L₁ y) := by
      simpa only [inv_smul_smul₀ hscale] using
        congrArg (fun z : TranslationSpace (S := Tℓ) tℓ => (e : ℝ)⁻¹ • z) h
    exact L₁.injective (hL₂ h')
  · intro w
    simp only [LinearMap.smul_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      map_smul, scalarExtensionDirection_eq_splitCocharacterBaseChange s hS]
    rfl

/-- Scalar-extension charts have uniformly comparable root distances. Completeness downstairs
makes the embedding closed, and affine segments in common apartments make its image convex. -/
theorem IsGaloisScalarExtension.closed_convex_range
    [Mono (CategoryTheory.Functor.map
      (GroupScheme.baseChange (algebraBaseMap k ℓ)) t).hom.hom.left]
    {D : KPApartmentData (S := Tℓ) (G := Gℓ) tℓ (IntegerValuation.order vℓ)} {e : ℕ}
    {θ : B.ReducedBuilding → D.ReducedBuilding}
    (hθ : IsGaloisScalarExtension ℓ vℓ t B s D e θ)
    (ht : IsMaximalSplitTorus (T := Tℓ) tℓ) (he : e ≠ 0)
    (hunit : ∃ t : kˣ, IntegerValuation.order v t = 1)
    (rootsUp : Fintype (relativeRoots (T := Tℓ) (G := Gℓ) tℓ))
    [mℓ : MetricSpace D.ReducedBuilding]
    (hm : D.IsRootDistanceMetric mℓ) (hnpc : IsNonpositivelyCurved D.ReducedBuilding) :
    Function.Injective θ ∧ IsClosed (Set.range θ) ∧ IsGeodesicallyConvex (Set.range θ) := by
  let : NormedAddCommGroup (TranslationSpace (S := Tℓ) (G := Gℓ) tℓ) :=
    @RootTranslationMetric.normedAddCommGroup ℓ _ Tℓ Gℓ _ tℓ rootsUp
  let : NormedSpace ℝ (TranslationSpace (S := Tℓ) (G := Gℓ) tℓ) :=
    @RootTranslationMetric.normedSpace ℓ _ Tℓ Gℓ _ tℓ rootsUp
  let : ContinuousSMul ℝ (TranslationSpace (S := Tℓ) (G := Gℓ) tℓ) :=
    IsBoundedSMul.continuousSMul
  obtain ⟨L, hL, hLq⟩ := exists_injective_scalarExtensionLinearMap B hθ.comp_eq ht he
  obtain ⟨α, hα, hαadd, _⟩ := hθ.apartment
  have hshift (d : TranslationSpace B.i) (a : B.Apartment) : α (d +ᵥ a) = L d +ᵥ α a := by
    obtain ⟨w, rfl⟩ := Submodule.mkQ_surjective (rootAnnihilator B.i) d
    rw [hαadd, hLq]
  have hap (a a' : B.Apartment) :
      (α a -ᵥ α a' : TranslationSpace (S := Tℓ) (G := Gℓ) tℓ) = L (a -ᵥ a') := by
    rw [← vadd_vsub (L (a -ᵥ a')) (α a'), ← hshift, vsub_vadd]
  have hdist (g : rationalPoints G) (a a' : B.Apartment) :
      dist (θ (g • B.apartmentMap a)) (θ (g • B.apartmentMap a')) =
        ‖L (a -ᵥ a')‖ := by
    rw [hθ.equivariant, hθ.equivariant, hα, hα, hm,
      @KPApartmentData.rootDistance_eq_norm_vsub ℓ _ Gℓ _ Tℓ tℓ _ rootsUp _ D, hap]
  have hcommon := B.hasCommonApartments hunit
  obtain ⟨d, hg, ha, hr⟩ := B.exists_retractionDistance hunit
  obtain ⟨m, hmd, hc, _, _⟩ := B.exists_metric_of_retractionDistance hcommon hg ha hr
  let := m
  let := hc
  have hdistBase (g : rationalPoints G) (a a' : B.Apartment) :
      dist (g • B.apartmentMap a) (g • B.apartmentMap a') =
        ‖(a -ᵥ a' : TranslationSpace B.i)‖ := by
    rw [hmd, hg, ha, B.apartment.rootDistance_eq_norm_vsub]
  let := RootTranslationMetric.finiteDimensional B.i
  have hLanti : ∃ K > 0, AntilipschitzWith K L :=
    L.exists_antilipschitzWith (LinearMap.ker_eq_bot.mpr hL)
  obtain ⟨K, _, hK⟩ := hLanti
  have hanti : AntilipschitzWith K θ := by
    apply antilipschitzWith_iff_le_mul_dist.mpr
    intro x y
    obtain ⟨g, a, a', hx, hy⟩ := hcommon x y
    change g • B.apartmentMap a = x at hx
    change g • B.apartmentMap a' = y at hy
    rw [← hx, ← hy, hdist g a a', hdistBase g a a']
    simpa only [dist_zero_right, map_zero] using
      (antilipschitzWith_iff_le_mul_dist.mp hK) (a -ᵥ a') 0
  let C : TranslationSpace B.i →L[ℝ] TranslationSpace (S := Tℓ) (G := Gℓ) tℓ :=
    ⟨L, L.continuous_of_finiteDimensional⟩
  have hlip : LipschitzWith ‖C‖₊ θ := by
    apply lipschitzWith_iff_dist_le_mul.mpr
    intro x y
    obtain ⟨g, a, a', hx, hy⟩ := hcommon x y
    change g • B.apartmentMap a = x at hx
    change g • B.apartmentMap a' = y at hy
    rw [← hx, ← hy, hdist g a a', hdistBase g a a']
    exact C.le_opNorm _
  refine ⟨hanti.injective, hanti.isClosed_range hlip.uniformContinuous, ?_⟩
  refine ⟨⟨_, Set.mem_range_self (B.apartmentMap (Classical.arbitrary B.Apartment))⟩, ?_⟩
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ γ hγ _ ⟨r, rfl⟩
  obtain ⟨g, a, a', hx, hy⟩ := hcommon x y
  subst x
  subst y
  let z : B.Apartment := (r : ℝ) • (a' -ᵥ a : TranslationSpace B.i) +ᵥ a
  let p := θ (g • B.apartmentMap a)
  let q := θ (g • B.apartmentMap a')
  let mz := θ (g • B.apartmentMap z)
  have hz : z -ᵥ a = (r : ℝ) • (a' -ᵥ a) := vadd_vsub _ _
  have hz' : a' -ᵥ z = (1 - (r : ℝ)) • (a' -ᵥ a) := by
    change a' -ᵥ ((r : ℝ) • (a' -ᵥ a) +ᵥ a) = _
    rw [vsub_vadd_eq_vsub_sub, sub_smul, one_smul]
  have hp : dist mz p = (r : ℝ) * dist q p := by
    change dist (θ (g • B.apartmentMap z)) (θ (g • B.apartmentMap a)) = _
    dsimp only [p, q]
    rw [hdist, hdist, hz, map_smul, norm_smul, Real.norm_of_nonneg r.property.1]
  have hq : dist q mz = (1 - (r : ℝ)) * dist q p := by
    change dist (θ (g • B.apartmentMap a')) (θ (g • B.apartmentMap z)) = _
    dsimp only [p, q]
    rw [hdist, hdist, hz', map_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr r.property.2)]
  rw [dist_comm mz p, dist_comm q p] at hp
  rw [dist_comm q mz, dist_comm q p] at hq
  exact ⟨g • B.apartmentMap z, eq_of_dist_eq_of_dist_add_eq hnpc
    (hp.trans (hγ.dist_source r).symm) (hq.trans (hγ.dist_target r).symm)
    (by rw [hp, hq]; ring)⟩

end Metric
end Langlands.Geometry.Building

namespace Langlands.Geometry.Metric.KP

/-- Convert nearest-point existence and uniqueness on a closed convex range
into existence and uniqueness in the domain of an injective map. -/
theorem existsUnique_nearestInDomain {X Y : Type*} [MetricSpace X] [CompleteSpace X]
    {θ : Y → X} (hinj : Function.Injective θ) (hclosed : IsClosed (Set.range θ))
    (hconvex : IsGeodesicallyConvex (Set.range θ)) (hnpc : IsNonpositivelyCurved X)
    (x : X) :
    ∃! y : Y, ∀ z : Y, dist (θ y) x ≤ dist (θ z) x := by
  have hgeo := isGeodesicSpace_of_complete_npc hnpc
  obtain ⟨⟨p, y, rfl⟩, hp⟩ := exists_nearestPoint hnpc hgeo hclosed hconvex x
  have hy (z : Y) : dist (θ y) x ≤ dist (θ z) x := by
    rw [dist_comm (θ y) x, dist_comm (θ z) x]
    exact hp ⟨θ z, Set.mem_range_self z⟩
  refine ⟨y, hy, fun z hz => hinj ?_⟩
  have heq : dist x (θ z) = dist x (θ y) := by
    rw [dist_comm x (θ z), dist_comm x (θ y)]
    exact le_antisymm (hz y) (hy z)
  exact congrArg Subtype.val
    (nearestPoint_unique hnpc hgeo hconvex x _ hp ⟨θ z, Set.mem_range_self z⟩ heq)

/-- A group-equivariant map into an isometric group action carries minimizers
to minimizers after translating the point being approximated. -/
theorem smul_minimizes_range_distance {X Y P Q : Type*} [MetricSpace X]
    [Group P] [Group Q] [MulAction P Y] [MulAction Q X] [IsIsometricSMul Q X]
    (ρ : P →* Q) {θ : Y → X} (hθ : ∀ (g : P) (y : Y), θ (g • y) = ρ g • θ y)
    (g : P) {x : X} {y : Y} (hy : ∀ z : Y, dist (θ y) x ≤ dist (θ z) x) :
    ∀ z : Y, dist (θ (g • y)) (ρ g • x) ≤ dist (θ z) (ρ g • x) := by
  intro z
  calc
    dist (θ (g • y)) (ρ g • x) = dist (θ y) x := by rw [hθ, dist_smul]
    _ ≤ dist (θ (g⁻¹ • z)) x := hy _
    _ = dist (θ (g • (g⁻¹ • z))) (ρ g • x) := by rw [hθ g, dist_smul]
    _ = dist (θ z) (ρ g • x) := by rw [smul_inv_smul]

end Langlands.Geometry.Metric.KP
