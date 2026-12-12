import Langlands.Covering.KazhdanPatterson.KPDiagonalStarSign
import Langlands.Covering.KazhdanPatterson.KPSplitHeckeIntegralDescent
import Langlands.Covering.KazhdanPatterson.KPTameCanonicalExtension

/-! # The unit orbital identity on the split torus -/

noncomputable section

namespace Langlands.KazhdanPatterson

open BaseChange GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa
open KTheory MeasureTheory
open TwistedVanDijk (leviEmbedding_mem_integralGL_iff leviEmbedding_mul_mem_integralGL_iff)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open scoped _root_.Topology

attribute [local instance] trivialCoefficientAction

section Spherical

variable {G C : Type*} [Group G] [Group C] {K : Subgroup G} {ζ : C →* G} {χ : C →* ℂˣ}

/-- Every spherical coset function is bi-invariant under the compact subgroup defining it. -/
theorem IsSphericalCosetFunction.biInvariant {x : G} {b : ℂ} {f : G → ℂ}
    (hf : IsSphericalCosetFunction K ζ χ x b f) :
    ∀ k₁ ∈ K, ∀ k₂ ∈ K, ∀ g, f (k₁ * g * k₂) = f g := by
  intro k₁ hk₁ k₂ hk₂ g
  by_cases hg : ∃ v₁ ∈ K, ∃ v₂ ∈ K, ∃ z, g = v₁ * x * ζ z * v₂
  · obtain ⟨v₁, hv₁, v₂, hv₂, z, rfl⟩ := hg
    simpa only [mul_assoc] using
      (hf.1 (k₁ * v₁) (K.mul_mem hk₁ hv₁) (v₂ * k₂) (K.mul_mem hv₂ hk₂) z).trans
        (hf.1 v₁ hv₁ v₂ hv₂ z).symm
  · have hg' : ¬ ∃ v₁ ∈ K, ∃ v₂ ∈ K, ∃ z, k₁ * g * k₂ = v₁ * x * ζ z * v₂ := by
      rintro ⟨v₁, hv₁, v₂, hv₂, z, he⟩
      refine hg ⟨k₁⁻¹ * v₁, K.mul_mem (K.inv_mem hk₁) hv₁,
        v₂ * k₂⁻¹, K.mul_mem hv₂ (K.inv_mem hk₂), z, ?_⟩
      calc
        g = k₁⁻¹ * (k₁ * g * k₂) * k₂⁻¹ := by group
        _ = _ := by rw [he]; simp only [mul_assoc]
    exact (hf.2 _ hg').trans (hf.2 _ hg).symm

/-- A function invariant under left multiplication by an open subgroup is continuous. -/
theorem continuous_of_openSubgroup_leftInvariant [TopologicalSpace G] [IsTopologicalGroup G]
    {φ : G → ℂ} (hK : IsOpen (K : Set G))
    (hφ : ∀ k ∈ K, ∀ x, φ (k * x) = φ x) : Continuous φ := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  apply (continuousAt_const (y := φ x)).congr_of_eventuallyEq
  have h : ∀ᶠ y in 𝓝 x, y * x⁻¹ ∈ K :=
    ((continuous_id.mul (continuous_const (y := x⁻¹))).continuousAt (x := x)).eventually
      (hK.mem_nhds (show x * x⁻¹ ∈ K by simp))
  filter_upwards [h] with y hy
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using hφ (y * x⁻¹) hy x

/-- Spherical coset functions for an open subgroup are continuous. -/
theorem IsSphericalCosetFunction.continuous [TopologicalSpace G] [IsTopologicalGroup G]
    {x : G} {b : ℂ} {f : G → ℂ} (hf : IsSphericalCosetFunction K ζ χ x b f)
    (hK : IsOpen (K : Set G)) : Continuous f :=
  continuous_of_openSubgroup_leftInvariant hK fun k hk g => by
    simpa only [mul_one] using hf.biInvariant k hk 1 K.one_mem g

end Spherical

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}

local notation "G" => GeneralLinear r F
local notation "K" => TwistedVanDijk.integralGL F r
local notation "B" => singletons r
local notation "U" => GeneralLinear.BlockShape.unipotentSubgroup B F

/-- A diagonal is integral modulo scalars if its entries all belong to a common scalar
multiple of the valuation units. -/
def kpDiagonalIntegralModuloScalars (a : Fin r → Fˣ) : Prop :=
  ∃ z : Fˣ, ∀ i, a i / z ∈ FML.unitGroup F

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem kpDiagonalIntegralModuloScalars_of_pow [NeZero n] {a : Fin r → Fˣ}
    (ha : kpDiagonalIntegralModuloScalars (a ^ n)) :
    kpDiagonalIntegralModuloScalars a := by
  obtain ⟨z, hz⟩ := ha
  rcases isEmpty_or_nonempty (Fin r) with hempty | hnonempty
  · exact ⟨1, fun i => (hempty.false i).elim⟩
  · obtain ⟨j⟩ := hnonempty
    refine ⟨a j, fun i => mem_unitGroup_of_pow_mem (NeZero.ne n) ?_⟩
    have h := (FML.unitGroup F).div_mem (hz i) (hz j)
    change (a i ^ n / z) / (a j ^ n / z) ∈ FML.unitGroup F at h
    rwa [div_div_div_cancel_right, ← div_pow] at h

private theorem kpDiagonalHalfModulus_eq_one_of_integralModuloScalars {a : Fin r → Fˣ}
    (ha : kpDiagonalIntegralModuloScalars a) : kpDiagonalHalfModulus F a = 1 := by
  obtain ⟨z, hz⟩ := ha
  have h (i j : Fin r) :
      LocalField.residueNormalizedAbsoluteValue F ((a i : F) / a j) = 1 := by
    have huv := (FML.unitGroup F).div_mem (hz i) (hz j)
    rw [div_div_div_cancel_right] at huv
    simpa only [Units.val_div_eq_div_val] using
      LocalField.residueNormalizedAbsoluteValue_unit F (a i / a j) huv
  simp [kpDiagonalHalfModulus, h]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem scalar_mem_center (z : Fˣ) : scalar (n := r) z ∈ Subgroup.center G := by
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
  exact ⟨z, rfl⟩

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem diagonal_mul_radical_mul_scalar_inv_mem_integral_iff
    (a : Fin r → Fˣ) (z : Fˣ) (u : U) :
    (diagonalUnits a * u.val) * (scalar z)⁻¹ ∈ K ↔
      (∀ i, a i / z ∈ FML.unitGroup F) ∧ u.val ∈ K := by
  have hc : Commute u.val (scalar z) :=
    Subgroup.mem_center_iff.mp (scalar_mem_center z) u.val
  rw [mul_assoc, hc.inv_right.eq, ← mul_assoc, ← map_inv scalar,
    ← diagonalUnits_const_eq_scalar, ← map_mul]
  rw [← leviEmbedding_singletonLevi_eq_diagonalUnits, leviEmbedding_mul_mem_integralGL_iff,
    ← leviEmbedding_mem_integralGL_iff, leviEmbedding_singletonLevi_eq_diagonalUnits,
    diagonalUnits_mem_integralSubgroup_iff]
  rfl

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem diagonal_unit_support (a : Fin r → Fˣ) (u : U) {k₁ k₂ : G}
    (hk₁ : k₁ ∈ K) (hk₂ : k₂ ∈ K) (z : Fˣ)
    (h : diagonalUnits a * u.val = k₁ * 1 * scalar z * k₂) :
    kpDiagonalIntegralModuloScalars a ∧ u.val ∈ K := by
  have hc : Commute k₂ (scalar z) :=
    Subgroup.mem_center_iff.mp (scalar_mem_center z) k₂
  have hm : (diagonalUnits a * u.val) * (scalar z)⁻¹ ∈ K := by
    rw [h, mul_one, mul_assoc k₁, ← hc.eq, ← mul_assoc, mul_assoc (k₁ * k₂),
      mul_inv_cancel, mul_one]
    exact Subgroup.mul_mem _ hk₁ hk₂
  obtain ⟨ha, hu⟩ := (diagonal_mul_radical_mul_scalar_inv_mem_integral_iff a z u).mp hm
  exact ⟨⟨z, ha⟩, hu⟩

variable (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (hn : (n : F) ≠ 0)
  (D : LocalSplitData (@projection (GeneralLinear r F) (rootsOfUnity n F) _ _ _ σ))

private theorem blockRadicalLift_mem_range_of_integral
    (hD : IsKPNormalizedIntegralSplitData σ D hn) (u : U) (hu : u.val ∈ K) :
    kpBlockRadicalLift σ hn B u ∈ D.lift.range := by
  let k : D.base := ⟨u.val, by
    change u.val ∈ D.base.toSubgroup
    rw [hD.1]
    exact hu⟩
  have hk : k.val ∈ upperUnipotent r F := by
    rw [← singletons_unipotentSubgroup]
    exact u.property
  have h := hD.2.2.2 k hk
  rw [kpParabolicTriple_U] at h
  obtain ⟨v, hv⟩ := h
  change kpBlockRadicalLift σ hn B v = D.lift k at hv
  have hvu : v = u := Subtype.ext (by
    rw [← projection_kpBlockRadicalLift σ hn B v, hv, D.projects])
  exact ⟨k, hvu ▸ hv.symm⟩

private theorem projection_mem_integral_of_mem_range
    (hD : IsKPNormalizedIntegralSplitData σ D hn) {k : σ.Extension}
    (hk : k ∈ D.lift.range) : projection σ k ∈ K := by
  obtain ⟨b, rfl⟩ := hk
  rw [D.projects]
  change b.val ∈ GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F)
  rw [← hD.1]
  exact b.property

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem exists_scalar_eq_projection_center (z : Subgroup.center σ.Extension) :
    ∃ b : Fˣ, projection σ z.val = scalar b := by
  have hz : projection σ z.val ∈ Subgroup.center G := by
    refine Subgroup.mem_center_iff.mpr fun g => ?_
    simpa only [map_mul, projection_sectionMap] using
      congrArg (projection σ) (Subgroup.mem_center_iff.mp z.property (sectionMap σ g))
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
  obtain ⟨b, hb⟩ := hz
  exact ⟨b, hb.symm⟩

set_option maxHeartbeats 800000 in
/-- The unit functions have equal normalized constant terms at a diagonal and its distinguished
power lift. The terms vanish unless the diagonal is integral modulo scalars. -/
theorem kpCoveredSplitConstantTerm_unit_eq [NeZero n]
    (hD : IsKPNormalizedIntegralSplitData σ D hn)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hA : ∀ w : rootsOfUnity n F, w ^ n = 1)
    (hσ : ∀ a b : Fin r → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
    (χt : Subgroup.center σ.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ)
    (hχ : ∀ z : Fˣ, χt ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n hA z⟩ = χ z)
    {φ : G → ℂ} {φt : σ.Extension → ℂ}
    (hφ : IsSphericalCosetFunction K scalar χ 1 1 φ)
    (hφt : IsSphericalCosetFunction D.lift.range (Subgroup.center σ.Extension).subtype χt 1 1 φt)
    (a : Fin r → Fˣ) :
    kpCoveredSplitConstantTerm σ hn φt a (sectionMap σ (diagonalUnits (a ^ n))) =
      kpSplitConstantTerm φ a := by
  classical
  rw [kpCoveredSplitConstantTerm, kpSplitConstantTerm, ← integral_const_mul, ← integral_const_mul]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun u => ?_
  change (kpDiagonalHalfModulus F (a ^ n) : ℂ) *
      φt (sectionMap σ (diagonalUnits (a ^ n)) * kpBlockRadicalLift σ hn B u) =
    (kpDiagonalHalfModulus F a : ℂ) * φ (diagonalUnits a * u.val)
  by_cases hs : kpDiagonalIntegralModuloScalars a ∧ u.val ∈ K
  · obtain ⟨⟨z, hz⟩, hu⟩ := hs
    let b : Fin r → Fˣ := fun i => a i / z
    have hb : b * (fun _ => z) = a := funext fun _ => div_mul_cancel ..
    have hbn : b ^ n * (fun _ => z ^ n) = a ^ n := by
      rw [← show (fun _ : Fin r => z) ^ n = (fun _ : Fin r => z ^ n) by rfl, ← mul_pow, hb]
    have hOrd (p : Fin r → Fˣ) (w : Fˣ) (h : ∀ i, p i / w ∈ FML.unitGroup F) :
        kpDiagonalHalfModulus F p = 1 :=
      kpDiagonalHalfModulus_eq_one_of_integralModuloScalars ⟨w, h⟩
    rw [hOrd a z hz, hOrd (a ^ n) (z ^ n) (fun i => by
      change a i ^ n / z ^ n ∈ FML.unitGroup F
      rw [← div_pow]
      exact (FML.unitGroup F).pow_mem (hz i) _)]
    simp only [Complex.ofReal_one, one_mul]
    have hK : diagonalUnits b * u.val ∈ K :=
      Subgroup.mul_mem _ ((diagonalUnits_mem_integralSubgroup_iff b).mpr hz) hu
    have hg : diagonalUnits a * u.val = (diagonalUnits b * u.val) * 1 * scalar z * 1 := by
      have hc : Commute u.val (scalar z) := Subgroup.mem_center_iff.mp (scalar_mem_center z) _
      rw [mul_one, mul_one, mul_assoc, hc.eq, ← mul_assoc, ← diagonalUnits_const_eq_scalar,
        ← map_mul, hb]
    let zt : Subgroup.center σ.Extension := ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n hA z⟩
    let bt := sectionMap σ (diagonalUnits (b ^ n))
    let ut := kpBlockRadicalLift σ hn B u
    have hbt : bt ∈ D.lift.range :=
      sectionMap_diagonalUnits_mem_range σ D hn hD
        (fun i => (FML.unitGroup F).pow_mem (hz i) _)
    have hut : ut ∈ D.lift.range := blockRadicalLift_mem_range_of_integral σ hn D hD u hu
    have hSection : bt * zt.val = sectionMap σ (diagonalUnits (a ^ n)) := by
      change sectionMap σ (diagonalUnits (b ^ n)) * sectionMap σ (scalar (z ^ n)) = _
      rw [← diagonalUnits_const_eq_scalar, NormalizedTwoCocycle.Extension.sectionMap_mul,
        hσ, map_pow, MonoidHom.pow_apply, hA, map_one, one_mul, ← map_mul, hbn]
    have ht : sectionMap σ (diagonalUnits (a ^ n)) * ut =
        (bt * ut) * 1 * zt.val * 1 := by
      have hc : Commute ut zt.val := Subgroup.mem_center_iff.mp zt.property ut
      rw [mul_one, mul_one, mul_assoc, hc.eq, ← mul_assoc, hSection]
    have hValue := hφt.1 _ (D.lift.range.mul_mem hbt hut) 1 D.lift.range.one_mem zt
    rw [Subgroup.subtype_apply] at hValue
    rw [ht, hg, hValue, hφ.1 _ hK 1 (Subgroup.one_mem _) z]
    exact congrArg (fun z : ℂˣ => (1 : ℂ) * (↑(z⁻¹) : ℂ)) (hχ z)
  · have hft : φt (sectionMap σ (diagonalUnits (a ^ n)) * kpBlockRadicalLift σ hn B u) = 0 := by
      apply hφt.2
      rintro ⟨k₁, hk₁, k₂, hk₂, z, he⟩
      obtain ⟨w, hw⟩ := exists_scalar_eq_projection_center σ z
      have h := congrArg (projection σ) he
      simp only [map_mul, projection_sectionMap, projection_kpBlockRadicalLift, map_one,
        Subgroup.subtype_apply, hw] at h
      have hp := diagonal_unit_support (a ^ n) u
        (projection_mem_integral_of_mem_range σ hn D hD hk₁)
        (projection_mem_integral_of_mem_range σ hn D hD hk₂) w h
      exact hs ⟨kpDiagonalIntegralModuloScalars_of_pow hp.1, hp.2⟩
    have hf : φ (diagonalUnits a * u.val) = 0 := by
      apply hφ.2
      rintro ⟨k₁, hk₁, k₂, hk₂, z, he⟩
      exact hs (diagonal_unit_support a u hk₁ hk₂ z he)
    rw [hft, hf, mul_zero, mul_zero]

set_option maxHeartbeats 800000 in
/-- The unit Hecke integral identity at a diagonal element whose `n`-th power is regular. -/
theorem kpHeckeIntegralIdentity_unit_diagonal [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty)
    (hA : ∀ w : rootsOfUnity n F, w ^ n = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let τ := κ.pointwiseMul (determinantTwist H c)
    ∀ (Dτ : LocalSplitData (projection τ)), IsKPNormalizedIntegralSplitData τ Dτ hn →
    ∀ (χt : Subgroup.center τ.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ),
    (∀ z : Fˣ, χt ⟨scalarPowerLift τ n z, scalarPowerLift_mem_center τ n hA z⟩ = χ z) →
    ∀ (φ : G → ℂ) (φt : τ.Extension → ℂ),
    IsSphericalCosetFunction K scalar χ 1 1 φ →
    IsSphericalCosetFunction Dτ.lift.range (Subgroup.center τ.Extension).subtype χt 1 1 φt →
    ∀ a : Fin r → Fˣ, JacquetLanglands.IsRegularSemisimple (diagonalUnits a ^ n) →
    KPHeckeIntegralIdentity τ φ φt (diagonalUnits a) (kpTwistedStarMap hn κ H c (diagonalUnits a)) := by
  intro κ τ Dτ hD χt χ hχ φ φt hφ hφt a ha
  let _ : TopologicalSpace τ.Extension := Dτ.topology
  let _ := Dτ.isTopologicalGroup
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    rcases hH with rfl | rfl
    · simp only [MonoidHom.inv_apply, hilbertNormResiduePairing_apply, ← mul_inv,
        hilbertNormResidue_mul_swap hζ, inv_one]
    · simpa only [inv_inv, hilbertNormResiduePairing_apply] using hilbertNormResidue_mul_swap hζ x y
  have hκ (b d : Fin r → Fˣ) : κ (diagonalUnits b, diagonalUnits d) = torusPairing H 0 b d :=
    steinbergKPCocycle_diagonal hc ψ n hn hA H 0 (fun i => hψ _) hskew b d
  have hτ (b d : Fin r → Fˣ) : τ (diagonalUnits b, diagonalUnits d) = torusPairing H c b d := by
    dsimp only [τ]
    rw [CentralTwoCocycle.pointwiseMul_apply, hκ, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits, torusPairing_apply,
      zpow_zero, mul_one, torusPairing_apply]
    rfl
  have hainj : Function.Injective (a ^ n) := (kp_isRegularSemisimple_diagonalUnits_iff (a ^ n)).1
    (by simpa only [map_pow] using ha)
  let δ := kpTwistedStarMap hn κ H c (diagonalUnits a)
  have hδ : projection τ δ = diagonalUnits a ^ n := projection_kpTwistedStarMap hn κ H c _
  have hC : ∀ x ∈ glCentralizer (diagonalUnits a), Commute (sectionMap τ x) δ := by
    intro x hx
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff] at hx
    apply commute_kpTwistedStarMap_of_commute_projection
    rw [projection_sectionMap]
    exact hx
  refine (kpHeckeIntegralIdentity_diagonal_iff_constantTerms τ hn Dτ hD a ha δ hδ hC
    φ (hφ.continuous (TwistedVanDijk.isOpen_integralGL r)) ?_
    φt (hφt.continuous hD.compact_open.2) ?_).2 ?_
  · intro k g
    exact hφ.biInvariant k.val⁻¹ (Subgroup.inv_mem _ k.property) k.val k.property g
  · intro k g
    have hk : Dτ.lift k ∈ Dτ.lift.range := ⟨k, rfl⟩
    exact hφt.biInvariant _ (Dτ.lift.range.inv_mem hk) _ hk g
  · change kpCoveredSplitConstantTerm τ hn φt a (kpTwistedStarMap hn κ H c (diagonalUnits a)) = _
    rw [kpTwistedStarMap_diagonalUnits hn hζ hA κ H c hH hκ a hainj]
    exact kpCoveredSplitConstantTerm_unit_eq τ hn Dτ hD H c hA hτ χt χ hχ hφ hφt a

end Langlands.KazhdanPatterson
