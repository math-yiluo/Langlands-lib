import Langlands.Covering.KazhdanPatterson.KPCoprimePowerUnitIdentity
import Langlands.Covering.KazhdanPatterson.KPSemisimpleLiftGeometry

/-! # The covered unit function on a finite-order centralizer -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter
open NormalizedTwoCocycle.Extension (inl inl_left projection projection_inl sectionMap projection_sectionMap)
open scoped _root_.Topology commutatorElement

attribute [local instance] trivialCoefficientAction

section PowerLifts

variable {G A : Type*} [Group G] [CommGroup A] [TopologicalSpace G] [IsTopologicalGroup G]
  (σ : CentralTwoCocycle G A) {n p : ℕ}

/-- Lifts of commuting elements commute if one of the base elements has iterated
powers tending to one along an exponent coprime to the kernel exponent. -/
theorem lifts_commute_of_tendsto_coprime_powers (D : LocalSplitData (projection σ))
    (hA : ∀ a : A, a ^ n = 1)
    (hnp : n.Coprime p) {x y : σ.Extension}
    (hxy : Commute (projection σ x) (projection σ y))
    (hlim : Tendsto (fun j : ℕ => projection σ x ^ (p ^ j)) atTop (𝓝 1)) : Commute y x := by
  let C := Subgroup.centralizer ({projection σ y} : Set G)
  let χ := σ.centralizerCommutatorCharacter (projection σ y)
  let J : OpenSubgroup C := ⟨χ.ker, isOpen_centralizerCommutatorCharacter_ker σ D y⟩
  let v : C := ⟨projection σ x, Subgroup.mem_centralizer_singleton_iff.mpr hxy.eq⟩
  have hv : v ^ n ∈ J := by
    change χ (v ^ n) = 1
    rw [map_pow, hA]
  have hV : Tendsto (fun j : ℕ => v ^ (p ^ j)) atTop (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    simpa only [Subgroup.coe_pow, Subgroup.coe_one] using hlim
  have him := (pow_mem_openSubgroup_iff_of_tendsto_coprime J hnp hV).mp hv
  exact (centralizerCommutatorCharacter_eq_one_iff σ y x v.property).mp him

/-- The power lift factors over a commuting product when one factor has
coprime powers tending to the identity. -/
theorem kpNthPowerLift_mul_of_tendsto_coprime_powers (D : LocalSplitData (projection σ))
    (hA : ∀ a : A, a ^ n = 1)
    (hnp : n.Coprime p) {s u : G} (hsu : Commute s u)
    (hu : Tendsto (fun j : ℕ => u ^ (p ^ j)) atTop (𝓝 1)) :
    kpNthPowerLift σ n (s * u) = kpNthPowerLift σ n s * kpNthPowerLift σ n u := by
  let y := sectionMap σ s
  let x := sectionMap σ u
  have hcomm : Commute y x := lifts_commute_of_tendsto_coprime_powers σ D hA hnp hsu.symm hu
  have hproj : projection σ (y * x) = s * u := by rw [map_mul]; rfl
  rw [← hproj, ← pow_eq_kpNthPowerLift σ hA, hcomm.mul_pow,
    pow_eq_kpNthPowerLift σ hA, pow_eq_kpNthPowerLift σ hA]
  rfl

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem conjugate_eq_mul_centralizerCommutatorCharacter (y x : σ.Extension)
    (h : projection σ x ∈ Subgroup.centralizer ({projection σ y} : Set G)) :
    x⁻¹ * y * x = inl σ (σ.centralizerCommutatorCharacter (projection σ y) ⟨projection σ x, h⟩) * y := by
  let a := σ.centralizerCommutatorCharacter (projection σ y) ⟨projection σ x, h⟩
  have hc : Commute (projection σ y) (projection σ x) :=
    (show Commute (projection σ x) (projection σ y) from
      Subgroup.mem_centralizer_singleton_iff.mp h).symm
  have he : ⁅y, x⁆ = inl σ a := by
    rw [σ.commutator_of_commute y x hc]
    rfl
  have hcom : Commute x (inl σ a) := Subgroup.mem_center_iff.mp (σ.inl_mem_center a) x
  calc
    _ = x⁻¹ * (⁅y, x⁆ * x) * y := by rw [commutatorElement_def]; group
    _ = _ := by rw [he, ← hcom.eq, inv_mul_cancel_left]

end PowerLifts

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {r n p : ℕ}

local notation "G" => GeneralLinear r F

/-- The central coefficient of the corrected star lift relative to the ordinary power lift. -/
def kpTwistedStarCoefficient (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (g : G) :
    rootsOfUnity n F :=
  kpDeterminantStarCorrection H c g *
    (if he : Even n then
      haveI : NeZero (2 : F) := ⟨fun h2 => hn (by
        obtain ⟨k, rfl⟩ := he
        rw [← two_mul, Nat.cast_mul, Nat.cast_ofNat, h2, zero_mul])⟩
      kpSignRootOfUnity he (kpStarSign g)
    else 1)

section Calculation

variable (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)

local notation "τ" => κ.pointwiseMul (determinantTwist (r := r) H c)

private theorem kpTwistedStarMap_eq_coefficient_mul_power (g : G) :
    kpTwistedStarMap hn κ H c g = inl τ (kpTwistedStarCoefficient hn H c g) * kpNthPowerLift τ n g := by
  unfold kpTwistedStarMap kpTwistedStarCoefficient kpStarMap
  split_ifs <;> simp only [map_mul, mul_assoc, mul_one]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem kpCoveredIntegralUnitFunction_inl_mul_lift
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r) H c))))
    (ε : rootsOfUnity n F →* ℂˣ) (a : rootsOfUnity n F) (k : D.base) :
    kpCoveredIntegralUnitFunction τ D ε (inl τ a * D.lift k) = (↑((ε a)⁻¹) : ℂ) := by
  classical
  have hp : projection τ (inl τ a * D.lift k) = k.val := by rw [map_mul, projection_inl, D.projects, one_mul]
  have hk : projection τ (inl τ a * D.lift k) ∈ D.base := by rw [hp]; exact k.property
  have he : (⟨projection τ (inl τ a * D.lift k), hk⟩ : D.base) = k := Subtype.ext hp
  rw [kpCoveredIntegralUnitFunction, dite_eq_left hk]
  dsimp only
  rw [he, mul_inv_cancel_right, inl_left]

open Classical in
/-- On the centralizer of `s ^ n`, the covered integral test at the star lift
is the integral test on the conjugate of `u` times the inverse coefficient
character of the scalar correction and the finite-order commutator. -/
theorem kpCoveredIntegralUnitFunction_star_mul_of_centralizer
    (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r) H c))))
    (ε : rootsOfUnity n F →* ℂˣ) (hnp : n.Coprime p) {s u x : G} (hs : s ∈ D.base)
    (hsu : Commute s u) (hu : Tendsto (fun j : ℕ => u ^ (p ^ j)) atTop (𝓝 1))
    (hx : x ∈ Subgroup.centralizer ({s ^ n} : Set G)) :
    kpCoveredIntegralUnitFunction τ D ε
        ((sectionMap τ x)⁻¹ * kpTwistedStarMap hn κ H c (s * u) * sectionMap τ x) =
      if x⁻¹ * u * x ∈ D.base then
        (↑((ε (kpTwistedStarCoefficient hn H c (s * u) *
          CentralTwoCocycle.centralizerCommutatorCharacter τ (s ^ n) ⟨x, hx⟩))⁻¹) : ℂ)
      else 0 := by
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  let X := sectionMap τ x
  let S := kpNthPowerLift τ n s
  let U := kpNthPowerLift τ n u
  let v := x⁻¹ * u * x
  let a := kpTwistedStarCoefficient hn H c (s * u)
  let b := CentralTwoCocycle.centralizerCommutatorCharacter τ (s ^ n) ⟨x, hx⟩
  have ha : X⁻¹ * inl τ a * X = inl τ a := by
    have hc : Commute X (inl τ a) :=
      Subgroup.mem_center_iff.mp (CentralTwoCocycle.inl_mem_center τ a) X
    rw [mul_assoc, ← hc.eq, inv_mul_cancel_left]
  have hsC : projection τ X ∈ Subgroup.centralizer ({projection τ S} : Set G) := by
    simpa only [X, S, projection_sectionMap, projection_kpNthPowerLift] using hx
  have hS : X⁻¹ * S * X = inl τ b * S := by
    simpa only [X, S, b, CentralTwoCocycle.centralizerCommutatorCharacter_apply,
      projection_sectionMap, projection_kpNthPowerLift] using
      conjugate_eq_mul_centralizerCommutatorCharacter τ S X hsC
  have hU : X⁻¹ * U * X = kpNthPowerLift τ n v := by
    simpa only [X, U, v, map_inv, projection_sectionMap, inv_inv] using
      (kpNthPowerLift_conj τ hA X⁻¹ u).symm
  have he : X⁻¹ * kpTwistedStarMap hn κ H c (s * u) * X =
      inl τ (a * b) * S * kpNthPowerLift τ n v := by
    calc
      _ = (X⁻¹ * inl τ a * X) * (X⁻¹ * S * X) * (X⁻¹ * U * X) := by
        rw [kpTwistedStarMap_eq_coefficient_mul_power,
          kpNthPowerLift_mul_of_tendsto_coprime_powers τ D hA hnp hsu hu]
        change X⁻¹ * (inl τ a * (S * U)) * X = _
        group
      _ = _ := by simp only [ha, hS, hU, map_mul, mul_assoc]
  have hpow (j : ℕ) : v ^ (p ^ j) = x⁻¹ * u ^ (p ^ j) * x := by
    simpa only [v, inv_inv] using (conj_pow (a := x⁻¹) (b := u) (i := p ^ j))
  have hv : Tendsto (fun j : ℕ => v ^ (p ^ j)) atTop (𝓝 1) := by
    simpa only [hpow, mul_one, inv_mul_cancel] using (hu.const_mul x⁻¹).mul_const x
  have hv' := pow_mem_openSubgroup_iff_of_tendsto_coprime D.base hnp hv
  change kpCoveredIntegralUnitFunction τ D ε (X⁻¹ * kpTwistedStarMap hn κ H c (s * u) * X) =
    if v ∈ D.base then (↑((ε (a * b))⁻¹) : ℂ) else 0
  rw [he]
  by_cases hvK : v ∈ D.base
  · have hsLift : S = D.lift ((⟨s, hs⟩ : D.base) ^ n) := by
      rw [map_pow, pow_eq_kpNthPowerLift τ hA, D.projects]
    have hvLift : kpNthPowerLift τ n v = D.lift ((⟨v, hvK⟩ : D.base) ^ n) := by
      rw [map_pow, pow_eq_kpNthPowerLift τ hA, D.projects]
    rw [ite_eq_left hvK, hsLift, hvLift, mul_assoc, ← map_mul, kpCoveredIntegralUnitFunction_inl_mul_lift]
  · have hproj : projection τ (inl τ (a * b) * S * kpNthPowerLift τ n v) ∉ D.base := by
      simp only [S, map_mul, projection_inl, one_mul, projection_kpNthPowerLift]
      intro hmem
      have h := D.base.mul_mem (D.base.inv_mem (D.base.pow_mem hs n)) hmem
      rw [inv_mul_cancel_left] at h
      exact hvK (hv'.mp h)
    rw [ite_eq_right hvK, kpCoveredIntegralUnitFunction, dite_eq_right hproj]

end Calculation

end Langlands.KazhdanPatterson
