import Langlands.Covering.KazhdanPatterson.KPHeckeOrbitalDescent
import Langlands.Covering.KazhdanPatterson.KPSphericalCosetSpan
import Langlands.BruhatTits.SpecialCompact.GeneralLinearIntegralCartanProof
import Langlands.LocalField.NormalizationConsumer

/-! # The Kazhdan–Patterson Hecke integrals in degree one -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)

attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ}

local notation "K" => GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F)

/-- In degree one, the projection identifies the cover with the base group. -/
def kpDegreeOneProjection (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F)) :
    σ.Extension ≃* GeneralLinear r F :=
  MulEquiv.ofBijective (projection σ) ⟨by
    intro x y he
    have h (a : rootsOfUnity 1 F) : a = 1 := by
      apply Subtype.ext
      change (a : Fˣ) = 1
      simpa only [mem_rootsOfUnity, pow_one] using a.property
    exact NormalizedTwoCocycle.Extension.ext ((h x.left).trans (h y.left).symm) he,
    NormalizedTwoCocycle.Extension.projection_surjective σ⟩

section SphericalTransport

variable (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F))
  (D : LocalSplitData (projection σ))

omit [IsNonarchimedeanLocalField F] in
private theorem mem_lift_range_iff_projection_mem (hD : D.base.toSubgroup = K) {x : σ.Extension} :
    x ∈ D.lift.range ↔ projection σ x ∈ K := by
  have hinj : Function.Injective (projection σ) := (kpDegreeOneProjection σ).injective
  constructor
  · rintro ⟨k, rfl⟩
    rw [D.projects, ← hD]
    exact k.property
  · intro hx
    have hx' : projection σ x ∈ D.base.toSubgroup := by rwa [hD]
    let k : D.base := ⟨projection σ x, hx'⟩
    exact ⟨k, hinj (D.projects k)⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem exists_scalarPowerLift_eq (hA : ∀ a : rootsOfUnity 1 F, a ^ 1 = 1)
    (z : Subgroup.center σ.Extension) :
    ∃ a : Fˣ, (⟨scalarPowerLift σ 1 a, scalarPowerLift_mem_center σ 1 hA a⟩ :
      Subgroup.center σ.Extension) = z := by
  have hinj : Function.Injective (projection σ) := (kpDegreeOneProjection σ).injective
  have hz : projection σ z.val ∈ Subgroup.center (GeneralLinear r F) := by
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    simpa only [map_mul, projection_sectionMap] using
      congrArg (projection σ) (Subgroup.mem_center_iff.mp z.property (sectionMap σ g))
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨a, ha⟩ := hz
  refine ⟨a, Subtype.ext (hinj ?_)⟩
  simpa only [projection_scalarPowerLift, pow_one] using ha

omit [IsNonarchimedeanLocalField F] in
/-- Pullback by the degree-one projection preserves the spherical coset functions,
including their normalization. -/
theorem isSphericalCosetFunction_comp_projection_degreeOne
    (hD : D.base.toSubgroup = K) (hA : ∀ a : rootsOfUnity 1 F, a ^ 1 = 1)
    (χt : Subgroup.center σ.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ)
    (hχ : ∀ a : Fˣ, χt ⟨scalarPowerLift σ 1 a, scalarPowerLift_mem_center σ 1 hA a⟩ = χ a)
    {x : GeneralLinear r F} {xt : σ.Extension} (hxt : projection σ xt = x)
    {b : ℂ} {φ : GeneralLinear r F → ℂ}
    (hφ : IsSphericalCosetFunction K GeneralLinear.scalar χ x b φ) :
    IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χt xt b
      (φ ∘ projection σ) := by
  have hinj : Function.Injective (projection σ) := (kpDegreeOneProjection σ).injective
  constructor
  · intro k₁ hk₁ k₂ hk₂ z
    obtain ⟨a, rfl⟩ := exists_scalarPowerLift_eq σ hA z
    rw [Function.comp_apply, map_mul, map_mul, map_mul, hxt, Subgroup.subtype_apply,
      projection_scalarPowerLift, pow_one, hχ]
    exact hφ.1 (projection σ k₁) ((mem_lift_range_iff_projection_mem σ D hD).mp hk₁)
      (projection σ k₂) ((mem_lift_range_iff_projection_mem σ D hD).mp hk₂) a
  · intro g hg
    apply hφ.2
    rintro ⟨k₁, hk₁, k₂, hk₂, a, he⟩
    apply hg
    refine ⟨sectionMap σ k₁, ?_, sectionMap σ k₂, ?_,
      ⟨scalarPowerLift σ 1 a, scalarPowerLift_mem_center σ 1 hA a⟩, hinj ?_⟩
    · exact (mem_lift_range_iff_projection_mem σ D hD).mpr (by simpa using hk₁)
    · exact (mem_lift_range_iff_projection_mem σ D hD).mpr (by simpa using hk₂)
    · simpa only [map_mul, projection_sectionMap, hxt, Subgroup.subtype_apply,
        projection_scalarPowerLift, pow_one] using he

end SphericalTransport

private theorem eq_of_isSphericalCosetFunction {G C : Type*} [Group G] [Group C]
    {J : Subgroup G} {ζ : C →* G} {χ : C →* ℂˣ} {x : G} {b : ℂ}
    {f f' : G → ℂ} (hf : IsSphericalCosetFunction J ζ χ x b f)
    (hf' : IsSphericalCosetFunction J ζ χ x b f') : f = f' := by
  funext g
  by_cases hg : ∃ k₁ ∈ J, ∃ k₂ ∈ J, ∃ c, g = k₁ * x * ζ c * k₂
  · obtain ⟨k₁, hk₁, k₂, hk₂, c, rfl⟩ := hg
    rw [hf.1 _ hk₁ _ hk₂, hf'.1 _ hk₁ _ hk₂]
  · rw [hf.2 g hg, hf'.2 g hg]

/-- In degree one, an orbital integral at a matching lift agrees with the ordinary
orbital integral of the function pulled back by projection. -/
theorem kpHeckeIntegralIdentity_degreeOne_of_pullback
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F))
    (φ : GeneralLinear r F → ℂ) {ξ : GeneralLinear r F} {ξs : σ.Extension}
    (hξs : projection σ ξs = ξ) :
    KPHeckeIntegralIdentity σ φ (φ ∘ projection σ) ξ ξs := by
  intro ν _ _
  rw [pow_one, coverOrbitalIntegral_comp_projection σ hξs]

/-- The unit orbital identity in degree one, for every element of the base group. -/
theorem kpHeckeIntegralIdentity_unit_degreeOne
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F))
    (D : LocalSplitData (projection σ)) (hD : D.base.toSubgroup = K)
    (hA : ∀ a : rootsOfUnity 1 F, a ^ 1 = 1)
    (χt : Subgroup.center σ.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ)
    (hχ : ∀ a : Fˣ, χt ⟨scalarPowerLift σ 1 a, scalarPowerLift_mem_center σ 1 hA a⟩ = χ a)
    {φ : GeneralLinear r F → ℂ} {φt : σ.Extension → ℂ}
    (hφ : IsSphericalCosetFunction K GeneralLinear.scalar χ 1 1 φ)
    (hφt : IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χt 1 1 φt)
    {ξ : GeneralLinear r F} {ξs : σ.Extension} (hξs : projection σ ξs = ξ) :
    KPHeckeIntegralIdentity σ φ φt ξ ξs := by
  have hProj : projection σ (1 : σ.Extension) = 1 := map_one _
  have he : φt = φ ∘ projection σ :=
    eq_of_isSphericalCosetFunction hφt
      (isSphericalCosetFunction_comp_projection_degreeOne σ D hD hA χt χ hχ hProj hφ)
  simpa only [he] using kpHeckeIntegralIdentity_degreeOne_of_pullback σ φ hξs

local notation "absF" => LocalField.residueNormalizedAbsoluteValue F

private theorem exists_dominant_cartan (g : GeneralLinear r F) :
    ∃ a : Fin r → Fˣ, Monotone (fun i => absF (a i : F)) ∧ ∃ k₁ ∈ K, ∃ k₂ ∈ K,
      g = k₁ * diagonalUnits a * k₂ := by
  let π := GroupScheme.SplitTorusValuation.uniformizerUnit F
  obtain ⟨lam, hlam, k₁, hk₁, k₂, hk₂, he⟩ := GeneralLinear.Cartan.exists_cartan
    (BruhatTits.SpecialCompact.uniformizerUnit_isUniformizingElement F) r g
  have hK {k : GeneralLinear r F} (hk : k ∈ GeneralLinear.Iwasawa.integralRange
      (ValuativeRel.valuation F) r) : k ∈ K := by
    obtain ⟨x, rfl⟩ := hk
    refine ⟨fun i j => (x.val i j).property, fun i j => ?_⟩
    rw [← map_inv]
    exact (x⁻¹.val i j).property
  refine ⟨fun i => π ^ lam i, ?_, k₁, hK hk₁, k₂, hK hk₂, he⟩
  intro i j hij
  have hπ : FML.ord F (π : F) = 1 := LocalField.ord_uniformizer F
  simp only [Units.val_zpow_eq_zpow_val, LocalField.residueNormalizedAbsoluteValue_zpow_of_ord_one F hπ]
  have hq : 1 ≤ (LocalField.residueCardinality F : ℝ) :=
    le_of_lt (by exact_mod_cast LocalField.residueCardinality_gt_one F)
  exact zpow_le_zpow_right₀ hq (neg_le_neg (hlam hij))

private theorem kpDiagonalHalfModulus_ne_zero (a : Fin r → Fˣ) :
    (kpDiagonalHalfModulus F a : ℂ) ≠ 0 := by
  have hpos : 0 < kpDiagonalHalfModulus F a := by
    unfold kpDiagonalHalfModulus
    refine Finset.prod_pos fun i _ => Finset.prod_pos fun j _ => ?_
    split_ifs
    · exact Real.sqrt_pos.2 ((absF).pos_iff.2 (div_ne_zero (a i).ne_zero (a j).ne_zero))
    · exact zero_lt_one
  exact_mod_cast hpos.ne'

/-- The prescribed values on the dominant basis give the degree-one orbital
identity for every spherical function. -/
theorem kpHeckeIntegralIdentity_transfer_degreeOne
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity 1 F))
    (D : LocalSplitData (projection σ)) (hD : D.base.toSubgroup = K)
    (hA : ∀ a : rootsOfUnity 1 F, a ^ 1 = 1)
    (χt : Subgroup.center σ.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ)
    (hχ : ∀ a : Fˣ, χt ⟨scalarPowerLift σ 1 a, scalarPowerLift_mem_center σ 1 hA a⟩ = χ a)
    (T : (GeneralLinear r F → ℂ) →ₗ[ℂ] (σ.Extension → ℂ))
    (hT : ∀ (a : Fin r → Fˣ) φ φt, Monotone (fun i => absF (a i : F)) →
      IsSphericalCosetFunction K GeneralLinear.scalar χ (diagonalUnits a)
        (kpDiagonalHalfModulus F a) φ →
      IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χt
        (sectionMap σ (diagonalUnits a)) (kpDiagonalHalfModulus F a) φt →
      T φ = φt)
    {φ : GeneralLinear r F → ℂ} (hφ : IsSphericalHeckeFunction K GeneralLinear.scalar χ φ)
    {ξ : GeneralLinear r F} {ξs : σ.Extension} (hξs : projection σ ξs = ξ) :
    KPHeckeIntegralIdentity σ φ (T φ) ξ ξs := by
  have hcenter : (GeneralLinear.scalar (n := r) (R := F)).range ≤
      Subgroup.center (GeneralLinear r F) := by
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  let I := {a : Fin r → Fˣ // Monotone (fun i => absF (a i : F))}
  have hrep (g : GeneralLinear r F) :
      ∃ a : I, sphericalCosetClass K GeneralLinear.scalar (diagonalUnits a.val) =
        sphericalCosetClass K GeneralLinear.scalar g := by
    obtain ⟨a, ha, k₁, hk₁, k₂, hk₂, h⟩ := exists_dominant_cartan g
    refine ⟨⟨a, ha⟩, (sphericalCosetClass_eq_iff _ _ hcenter).mpr
      ⟨k₁, hk₁, k₂, hk₂, 1, ?_⟩⟩
    simpa using h
  let P := LinearMap.funLeft ℂ ℂ (projection σ)
  have hOn : Set.EqOn T P {f | ∃ a : I, IsSphericalCosetFunction K GeneralLinear.scalar χ
      (diagonalUnits a.val) (kpDiagonalHalfModulus F a.val) f} := by
    rintro f ⟨a, hf⟩
    exact hT a.val f (P f) a.property hf
      (isSphericalCosetFunction_comp_projection_degreeOne σ D hD hA χt χ hχ
        (projection_sectionMap σ _) hf)
  have hspan := mem_span_sphericalCosetFunctions K GeneralLinear.scalar hcenter χ
    (fun a : I => diagonalUnits a.val) (fun a => (kpDiagonalHalfModulus F a.val : ℂ))
    hrep (fun a => kpDiagonalHalfModulus_ne_zero a.val) hφ
  have hTf : T φ = P φ := LinearMap.eqOn_span hOn hspan
  rw [hTf]
  exact kpHeckeIntegralIdentity_degreeOne_of_pullback σ φ hξs

end Langlands.KazhdanPatterson
