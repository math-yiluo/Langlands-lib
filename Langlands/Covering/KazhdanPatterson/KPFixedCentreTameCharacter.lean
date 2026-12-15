import Langlands.Covering.KazhdanPatterson.KPTameTupleSeries
import Langlands.Covering.KazhdanPatterson.KPScalarPowerValues
import Langlands.Covering.KazhdanPatterson.CoveredLeviCentralExtension

/-! # Canonical tame inducing characters with prescribed ambient centre -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension
open ValuativeRel

attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

local notation "T" => leviPreimage (singletons r) σ
local notation "Z" => Subgroup.center T
local notation "C" => Subgroup.center σ.Extension

/-- Restrict the inclusion of the ambient centre to the centre of the covered torus. -/
def kpCentreToTorus : C →* Z :=
  (Subgroup.inclusion (center_le_leviPreimage (singletons r) σ)).codRestrict _ fun z =>
    Subgroup.mem_center_iff.mpr fun t => Subtype.ext (Subgroup.mem_center_iff.mp z.property t.val)

variable (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

local notation "S" => kpTorusPowerSection σ H c n hA hσ

/-- The ambient centre and the diagonal power section together in the torus centre. -/
def kpCentrePowerSection : (C × (Fin r → Fˣ)) →* Z :=
  { toFun := fun z => kpCentreToTorus σ z.1 * S z.2
    map_one' := by simp
    map_mul' := by
      intro x y
      simp only [Prod.fst_mul, Prod.snd_mul, map_mul, mul_assoc]
      rw [← mul_assoc (kpCentreToTorus σ y.1), ← mul_assoc (S x.2)]
      have hc : kpCentreToTorus σ y.1 * S x.2 = S x.2 * kpCentreToTorus σ y.1 :=
        Subtype.ext (Subgroup.mem_center_iff.mp (S x.2).property _)
      rw [hc] }

local notation "A" => kpCentrePowerSection σ H c hA hσ

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n]
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hr : 0 < r) (hζ : (primitiveRoots n F).Nonempty)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

include hr hn hH hσ hA in
private theorem centre_iff (x : σ.Extension) :
    x ∈ C ↔ ∃ a : Fˣ, projection σ x = GeneralLinear.scalar (a ^ scalarCenterExponent n r c) := by
  obtain ⟨ξ, hξ⟩ := id hζ
  have hp := (mem_primitiveRoots (NeZero.pos n)).mp hξ
  have hu : IsPrimitiveRoot (Units.mk0 ξ (hp.ne_zero (NeZero.ne n))) n :=
    IsPrimitiveRoot.coe_units_iff.mp hp
  exact cover_mem_center_iff_scalarCenterExponent σ H c hσ hr (hilbertNormResiduePairing_skew hζ hH)
    n (NeZero.pos n) hn hA (hilbertNormResiduePairing_radical hζ hH) hu x

include hr hn hH in
private theorem centre_generation {x : T} (hx : x ∈ kpTameInducingSubgroup σ c) :
    ∃ z, ∃ u : Fin r → Fˣ, (∀ i, u i ∈ FML.unitGroup F) ∧ x = (A z).val * torusSection σ u := by
  obtain ⟨δ, hδ, hj⟩ := hx
  obtain ⟨u₀, hu₀, a', ⟨a, rfl⟩, rfl⟩ := Subgroup.mem_sup.mp hδ
  choose uj huj b' hb' hjb using fun j => Subgroup.mem_sup.mp (hj j)
  choose b hb using hb'
  let u : Fin r → Fˣ := fun j => u₀ * uj j
  have ht : torusUnits σ x =
      (fun _ => a ^ (n / n.gcd ((r : ℤ) - 1 + 2 * r * c).natAbs)) * b ^ n * u := by
    funext j
    have h := hjb j
    rw [eq_div_iff_mul_eq'] at h
    rw [← h, ← hb j]
    simp only [u, Pi.mul_apply, Pi.pow_apply, powMonoidHom_apply]
    ac_rfl
  let y := (S b).val * torusSection σ u
  have hz : x.val * y.val⁻¹ ∈ C := by
    refine (centre_iff σ H c hA hσ hn hr hζ hH _).mpr ⟨a, ?_⟩
    rw [map_mul, map_inv, ← diagonalUnits_kpTorusCoordinates σ x]
    change diagonalUnits (torusUnits σ x) * (diagonalUnits (b ^ n) * diagonalUnits u)⁻¹ = _
    rw [ht, map_mul, map_mul, diagonalUnits_const_eq_scalar, mul_assoc _ _ (diagonalUnits u), mul_inv_cancel_right]
    rfl
  refine ⟨(⟨_, hz⟩, b), u, fun i => mul_mem hu₀ (huj i), Subtype.ext ?_⟩
  change x.val = x.val * y.val⁻¹ * (S b).val.val * (torusSection σ u).val
  rw [mul_assoc _ (S b).val.val]
  exact (inv_mul_cancel_right x.val y.val).symm

variable (ω₀ : Subgroup.center σ.Extension →* ℂˣ) (χ : Fin r → Fˣ →* ℂˣ)
  (hu : ∀ i x, x ∈ FML.unitGroup F → χ i x = 1)
  (hω₀ : ∀ z : Subgroup.center σ.Extension, z.val ∈ D.lift.range → ω₀ z = 1)
  (hp : ∀ a : Fˣ, ω₀ ⟨_, scalarPowerLift_mem_center σ n hA a⟩ = kpTupleCharacter χ (fun _ => a))

include hr hD hH hu hω₀ hp in
private theorem centre_integral (z : C) (t : Fin r → Fˣ)
    (h : (A (z,t)).val.val ∈ D.lift.range) : ω₀ z * kpTupleCharacter χ t = 1 := by
  let j : Fin r := ⟨0, hr⟩
  let s : Fin r → Fˣ := fun _ => t j
  obtain ⟨a, ha⟩ := (centre_iff σ H c hA hσ hn hr hζ hH _).mp z.property
  have he : torusUnits σ (A (z,t)).val = (fun _ => a ^ scalarCenterExponent n r c) * t ^ n := by
    rw [torusUnits_eq_iff, map_mul, diagonalUnits_const_eq_scalar]
    change projection σ (z.val * (S t).val.val) = _
    rw [map_mul, ha]
    rfl
  have hint (i) := torusUnits_mem_unitGroup_of_mem_range σ D hn hD h i
  have hv (i) : (t / s) i ∈ FML.unitGroup F := by
    apply mem_unitGroup_of_pow_mem (NeZero.ne n)
    have hm := (FML.unitGroup F).div_mem (hint i) (hint j)
    simpa only [he, Pi.mul_apply, Pi.pow_apply, mul_div_mul_left_eq_div, Pi.div_apply, s, div_pow]
      using hm
  have hs : kpTupleCharacter χ t = kpTupleCharacter χ s := by
    rw [← div_eq_one, ← map_div]
    change (∏ i, χ i ((t / s) i)) = 1
    exact Finset.prod_eq_one fun i _ => hu i _ (hv i)
  let w : C := ⟨_, scalarPowerLift_mem_center σ n hA (t j)⟩
  have hw : (S s).val.val = w.val := by
    change sectionMap σ (diagonalUnits (fun _ : Fin r => t j ^ n)) = _
    rw [diagonalUnits_const_eq_scalar]
    rfl
  rw [hs, show kpTupleCharacter χ s = ω₀ w from (hp (t j)).symm, ← map_mul]
  apply hω₀
  have hh : (S (t / s)).val.val ∈ D.lift.range :=
    sectionMap_diagonalUnits_mem_range σ D hn hD (t := (t / s) ^ n) (fun i => pow_mem (hv i) n)
  rw [map_div, Subgroup.coe_div, Subgroup.coe_div, hw] at hh
  change z.val * (S t).val.val ∈ D.lift.range at h
  change z.val * w.val ∈ D.lift.range
  have h' := D.lift.range.div_mem h hh
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc (S t).val.val,
    (Subgroup.mem_center_iff.mp w.property _), mul_assoc w.val, mul_inv_cancel, mul_one] at h'
  exact h'

include hr hD hH hu hω₀ hp in
/-- Compatible ambient and tuple characters determine a canonical tame inducing datum. -/
theorem exists_kpTameTupleCharacter_withCentre
    (htame : (n : 𝓀[F]) ≠ 0) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (hε : ∀ a, ω₀ ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a) :
    ∃ P : KPPrincipalSeriesCharacter σ D ε, P.IsCanonicalTame σ D c ∧
      (∀ t, P.centralCharacter (S t) = kpTupleCharacter χ t) ∧
      ∀ z, P.centralCharacter (kpCentreToTorus σ z) = ω₀ z := by
  let Λ := kpTameInducingSubgroup σ c
  have hm := isMaximalCommutative_kpTameInducingSubgroup σ H c hσ hζ hH htame
  let ι := (Subgroup.inclusion hm.center_le).comp (A)
  let J : Subgroup Λ := D.lift.range.comap ((T).subtype.comp Λ.subtype)
  have hc : ∀ z g, ι z * g = g * ι z := fun z g =>
    Subtype.ext (Subgroup.mem_center_iff.mp (A z).property (g : T)).symm
  have hg : ∀ g : Λ, ∃ z, ∃ k ∈ J, g = ι z * k := by
    intro g
    obtain ⟨z, u, h, he⟩ := centre_generation σ H c hA hσ hn hr hζ hH g.property
    exact ⟨z, ⟨torusSection σ u, torusSection_mem_kpTameInducingSubgroup σ c h⟩,
      sectionMap_diagonalUnits_mem_range σ D hn hD h, Subtype.ext he⟩
  let ω : (C × (Fin r → Fˣ)) →* ℂˣ :=
    ω₀.comp (MonoidHom.fst _ (Fin r → Fˣ)) * (kpTupleCharacter χ).comp (MonoidHom.snd C _)
  have hw : ∀ z, ι z ∈ J → ω z = 1 := by
    rintro ⟨z,t⟩ h
    exact centre_integral σ H c hA hσ D hn hD hr hζ hH ω₀ χ hu hω₀ hp z t h
  obtain ⟨μ, ⟨hμ, hJ⟩, _⟩ := exists_unique_extension_of_central_mul ι hc J hg ω hw
  have hcont : letI := D.topology; Continuous μ := by
    let := D.topology
    have := D.isTopologicalGroup
    apply Weil.continuous_of_open_kernel
    refine Subgroup.isOpen_mono (H₁ := J) (fun k hk => hJ k hk) ?_
    exact (hD.compact_open.2).preimage (continuous_subtype_val.comp continuous_subtype_val)
  have he (z : C) (t : Fin r → Fˣ) :
      μ (ι (z,t)) = ω₀ z * kpTupleCharacter χ t := DFunLike.congr_fun hμ (z,t)
  have hz (z : C) : μ (Subgroup.inclusion hm.center_le (kpCentreToTorus σ z)) = ω₀ z := by
    have h := he z 1
    have e : A (z,1) = kpCentreToTorus σ z := by
      change _ * S 1 = _
      rw [map_one, mul_one]
    simp only [ι, MonoidHom.comp_apply, e, map_one, mul_one] at h
    exact h
  refine ⟨⟨Λ, hm, μ, hcont, ?_⟩, ⟨rfl, fun x hx => hJ x hx⟩, ?_, hz⟩
  · intro a
    exact (hz ⟨inl σ a, σ.inl_mem_center a⟩).trans (hε a)
  · intro t
    have h := he 1 t
    have e : A (1,t) = S t := by
      change kpCentreToTorus σ 1 * S t = _
      rw [map_one, one_mul]
    simp only [ι, MonoidHom.comp_apply, e, map_one, one_mul] at h
    exact h

end Langlands.KazhdanPatterson
