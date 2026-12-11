import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalizationGenuineCharacter
import Langlands.Covering.KazhdanPatterson.KPRankTwoAdelicCoverData
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussPowerIdeleCharacter
import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussRootExponent
import Langlands.Covering.KazhdanPatterson.KPRankTwoWhittakerExtensionProof

/-! # The prescribed Gauss character on the rank-two power center -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter KTheory Langlands.Global IsDedekindDomain WeilHilbertSymbol
open Langlands.Covering.GenuineAutomorphic
open KPRankTwoGaussHecke KPRankTwoWhittakerExtension
open NormalizedTwoCocycle.Extension (inl projection)
open scoped NumberField NNReal

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) 2) A)

local notation "M" => kpPowerCenterPreimage D 0
local notation "diag" => GroupScheme.GeneralLinear.diagonalMatrixUnits (Adeles K)
local notation "R[" K ", " S "]" => Set.integer (R := 𝓞 K) (S : Set (FinitePlace K)) K
local notation "‖" x "‖ᵢ" => (((IdeleAbsoluteValue.full K x : ℝ≥0) : ℝ))

theorem kpRankTwoPowerCoordinates_eq {m : M} {t : Fin 2 → Ideles K}
    (ht : kpNumberFieldAdelicProjection D m = diag t) :
    kpPowerCenterCoordinates D 0 m = t :=
  diagonalMatrixUnits_injective_of_commRing ((kpPowerCenterCoordinates_spec D 0 m).trans ht)

/-- In the rank-two cover at `c = 0`, each coordinate of the power center is a power idele. -/
def kpRankTwoPowerIdeleCoordinate (i : Fin 2) : M →* powerIdeleGroup K n :=
  ((Pi.evalMonoidHom (fun _ : Fin 2 => Ideles K) i).comp
    (kpPowerCenterCoordinates D 0)).codRestrict (powerIdeleGroup K n) (fun m => by
      obtain ⟨t, ht, htm⟩ := m.property
      obtain ⟨a, ha⟩ := (mem_torusScalarPowerSubgroup_two_zero_iff (n := n) t).mp ht
      change kpPowerCenterCoordinates D 0 m i ∈ powerIdeleGroup K n
      rw [kpRankTwoPowerCoordinates_eq D htm.symm]
      exact ⟨a i, congrFun ha i⟩)

theorem kpRankTwoPowerIdeleCoordinate_val (i : Fin 2) (m : M) :
    (kpRankTwoPowerIdeleCoordinate D i m).val = kpPowerCenterCoordinates D 0 m i := rfl

variable {S : Finset (FinitePlace K)} [IsPrincipalIdealRing R[K, S]]
  {φ : KPGaussSeriesCharacter K S n} {χ : HeckeCharacter K}

private def gaussPowerTwist (hχ : φ.IsHeckeExtension χ) (κ : M →* ℂˣ) : M →* ℂˣ :=
  κ * ((powerIdeleCharacter (NeZero.ne n) hχ).toMonoidHom.comp
    (kpRankTwoPowerIdeleCoordinate D 0))⁻¹

/-- Multiply a genuine base character by the inverse of the Gauss character and by the
inverse idele norm in the first power coordinate. -/
def kpRankTwoGaussInducingCharacter (hχ : φ.IsHeckeExtension χ) (κ : M →* ℂˣ) : M →* ℂˣ :=
  kpEisensteinTwist D 0 ![-1, 0] (gaussPowerTwist D hχ κ)

theorem kpRankTwoGaussInducingCharacter_apply (hχ : φ.IsHeckeExtension χ)
    (κ : M →* ℂˣ) (m : M) :
    (kpRankTwoGaussInducingCharacter D hχ κ m : ℂ) =
      (κ m : ℂ) *
        (powerIdeleCharacter (NeZero.ne n) hχ (kpRankTwoPowerIdeleCoordinate D 0 m) : ℂ)⁻¹ *
          borelHeightCharacter ![-1, 0] (kpPowerCenterCoordinates D 0 m) := by
  rw [kpRankTwoGaussInducingCharacter, kpEisensteinTwist_apply]
  change (↑(κ m * (powerIdeleCharacter (NeZero.ne n) hχ
    (kpRankTwoPowerIdeleCoordinate D 0 m))⁻¹) : ℂ) * _ = _
  rw [Units.val_mul, Units.val_inv_eq_inv_val]

section Topology

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

include hOpen hπ in
theorem continuous_kpRankTwoPowerIdeleCoordinate (i : Fin 2) :
    letI := D.adelicTopology
    Continuous (kpRankTwoPowerIdeleCoordinate D i) := by
  let _ := D.adelicTopology
  let _ := D.adelic_isTopologicalGroup hOpen
  apply Continuous.subtype_mk
  let t := kpPowerCenterCoordinates D 0
  have he (m : M) : (t m i : Adeles K) = (kpNumberFieldAdelicProjection D m).val i i := by
    have h := congrArg (fun g : AdelicGL K 2 => g.val i i) (kpPowerCenterCoordinates_spec D 0 m)
    simpa only [GroupScheme.GeneralLinear.diagonalMatrixUnits_val, Matrix.diagonal_apply_eq] using h
  have hv : Continuous (fun m : M => (t m i : Adeles K)) := by
    simp only [he]
    exact (Units.continuous_val.comp
      ((kpNumberFieldAdelicProjection_continuous D hOpen hπ).comp continuous_subtype_val)).matrix_elem i i
  apply Units.continuous_iff.mpr
  refine ⟨hv, ?_⟩
  have hi := hv.comp (continuous_inv (G := M))
  change Continuous (fun m : M => (t m⁻¹ i : Adeles K)) at hi
  change Continuous (fun m : M => (↑((t m i)⁻¹) : Adeles K))
  simpa only [map_inv, Pi.inv_apply] using hi

include hOpen hπ in
theorem kpRankTwoGaussInducingCharacter_isKPEisensteinCharacter
    {σ : RationalGL K 2 →* D.cocycle.Extension}
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K 2 γ)
    {ε : A →* ℂˣ} {κ : M →* ℂˣ} (hκ : IsKPEisensteinCharacter D 0 σ ε κ)
    (hχ : φ.IsHeckeExtension χ) :
    IsKPEisensteinCharacter D 0 σ ε (kpRankTwoGaussInducingCharacter D hχ κ) := by
  let _ := D.adelicTopology
  let f := powerIdeleCharacter (NeZero.ne n) hχ
  have hc : Continuous (fun m => f (kpRankTwoPowerIdeleCoordinate D 0 m)) :=
    f.continuous.comp (continuous_kpRankTwoPowerIdeleCoordinate D hOpen hπ 0)
  have hbase : IsKPEisensteinCharacter D 0 σ ε (gaussPowerTwist D hχ κ) := by
    refine ⟨hκ.1.mul hc.inv, fun a => ?_, fun t m hm => ?_⟩
    · let m : M := ⟨inl D.cocycle a, inl_mem_kpPowerCenterPreimage D 0 a⟩
      have hcoord : kpRankTwoPowerIdeleCoordinate D 0 m = 1 := by
        apply Subtype.ext
        rw [kpRankTwoPowerIdeleCoordinate_val,
          kpRankTwoPowerCoordinates_eq D (t := 1) (by
            rw [map_one]
            exact kpNumberFieldAdelicProjection_inl D a)]
        rfl
      change κ m * (f (kpRankTwoPowerIdeleCoordinate D 0 m))⁻¹ = ε a
      rw [hκ.2.1, hcoord, map_one, inv_one, mul_one]
    · have hcoord : (kpRankTwoPowerIdeleCoordinate D 0 m).val = diagonalUnits K (t 0) := by
        rw [kpRankTwoPowerIdeleCoordinate_val, kpRankTwoPowerCoordinates_eq D
          (show kpNumberFieldAdelicProjection D m = diag (fun i => diagonalUnits K (t i)) by
            rw [hm, hσ, adelicGL_rational_diagonalMatrixUnits]
            rfl)]
      change κ m * (f (kpRankTwoPowerIdeleCoordinate D 0 m))⁻¹ = 1
      rw [hκ.2.2 t m hm, show f (kpRankTwoPowerIdeleCoordinate D 0 m) = 1 from
        powerIdeleCharacter_of_principal (NeZero.ne n) hχ _ hcoord, inv_one, mul_one]
  exact hbase.twist D 0 hOpen hπ hσ ![-1, 0]

end Topology

theorem kpRankTwoGaussInducingCharacter_exponent {κ : M →* ℂˣ}
    (hκ : ∀ m, ‖(κ m : ℂ)‖ = 1) (hχ : φ.IsHeckeExtension χ)
    {σ : ℝ} (hφ : φ.HasAbsoluteExponent σ) :
    IsKPEisensteinExponent D 0 (kpRankTwoGaussInducingCharacter D hχ κ) ![σ - 1, 0] := by
  have hbase : IsKPEisensteinExponent D 0 (gaussPowerTwist D hχ κ) ![σ, 0] := by
    intro m t ht
    let f := powerIdeleCharacter (NeZero.ne n) hχ
    obtain ⟨x, hx⟩ := (powMonoidHom n : Ideles K →* Ideles K).rangeRestrict_surjective
      (kpRankTwoPowerIdeleCoordinate D 0 m)
    have hxpow : x ^ n = t 0 := by
      have h := congrArg Subtype.val hx
      rwa [kpRankTwoPowerIdeleCoordinate_val, kpRankTwoPowerCoordinates_eq D ht] at h
    change ‖(↑(κ m * (f (kpRankTwoPowerIdeleCoordinate D 0 m))⁻¹) : ℂ)‖ = _
    rw [Units.val_mul, Units.val_inv_eq_inv_val, norm_mul, hκ, one_mul, norm_inv,
      ← hx, show f (toPowerIdele K n x) = χ.onIdeles x from
        powerIdeleCharacter_toPowerIdele (NeZero.ne n) hχ x, hχ.norm_onIdeles hφ,
      Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.rpow_zero,
      mul_one, ← hxpow, map_pow, Units.val_pow_eq_pow_val, NNReal.coe_pow]
    rw [← Real.rpow_neg (IdeleAbsoluteValue.full_pos K x).le, ← Real.rpow_natCast,
      ← Real.rpow_mul (IdeleAbsoluteValue.full_pos K x).le]
    ring_nf
  have hl : (fun i : Fin 2 => (![σ, 0] : Fin 2 → ℝ) i + ((![-1, 0] : Fin 2 → ℂ) i).re) =
      ![σ - 1, 0] := by
    funext i
    fin_cases i <;> simp [sub_eq_add_neg]
  exact hl ▸ hbase.twist D 0 ![-1, 0]

set_option maxHeartbeats 600000 in
theorem kpRankTwoGaussInducingCharacter_powerCoroot {κ : M →* ℂˣ}
    (hχ : φ.IsHeckeExtension χ) (x : Ideles K)
    (hκ : κ (kpAdelicPowerCoroot D 0 (by decide : (0 : Fin 2) ≠ 1) x) = 1) :
    kpRankTwoGaussInducingCharacter D hχ κ
      (kpAdelicPowerCoroot D 0 (by decide : (0 : Fin 2) ≠ 1) x) =
        (kpGaussRootCharacter n χ).onIdeles x := by
  let hij : (0 : Fin 2) ≠ 1 := by decide
  let m := kpAdelicPowerCoroot D 0 hij x
  have hp : kpNumberFieldAdelicProjection D m = diag (kpAdelicCorootCoordinates 0 1 (x ^ n)) :=
    kpAdelicCorootLift_projects D hij (x ^ n)
  have hm : kpRankTwoPowerIdeleCoordinate D 0 m = toPowerIdele K n x := by
    apply Subtype.ext
    rw [kpRankTwoPowerIdeleCoordinate_val, kpRankTwoPowerCoordinates_eq D hp]
    change kpAdelicCorootCoordinates 0 1 (x ^ n) 0 = x ^ n
    simp [kpAdelicCorootCoordinates]
  change kpEisensteinTwist D 0 ![-1, 0] (gaussPowerTwist D hχ κ)
    (kpAdelicPowerCoroot D 0 hij x) = _
  rw [kpEisensteinTwist_powerCoroot D 0 _ _ hij x]
  have hbase : gaussPowerTwist D hχ κ m = (χ.onIdeles x)⁻¹ := by
    change κ m * (powerIdeleCharacter (NeZero.ne n) hχ (kpRankTwoPowerIdeleCoordinate D 0 m))⁻¹ =
      (χ.onIdeles x)⁻¹
    rw [show κ m = 1 from hκ, hm, powerIdeleCharacter_toPowerIdele, one_mul]
  rw [hbase]
  have hν : (n : ℂ) * ((![-1, 0] : Fin 2 → ℂ) 0 - (![-1, 0] : Fin 2 → ℂ) 1) = -(n : ℂ) := by
    simp
  rw [hν]
  rfl

variable {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)

omit [CommGroup A] in
theorem KPRankTwoAdelicCoverData.gaussInducingCharacter_rootCharacter
    {κ : kpPowerCenterPreimage C.datum 0 →* ℂˣ} (hχ : φ.IsHeckeExtension χ)
    (hκ : ∀ x : Ideles K, κ (kpAdelicPowerCoroot C.datum 0 (by decide : (0 : Fin 2) ≠ 1) x) = 1) :
    IsKPRootPowerHeckeCharacter C.datum 0 (kpRankTwoGaussInducingCharacter C.datum hχ κ)
      0 1 (kpGaussRootCharacter n χ) := by
  intro x m m' hm hm' hp
  have hw := kpRootPowerLift_eq_kpAdelicCorootLift hζ 0 C.hc C.ρ C.hJ C.split C.split_right
    C.hcoeff (by decide : (0 : Fin 2) ≠ 1) x
  change kpNumberFieldAdelicProjection C.datum m = kpCorootMatrix 0 1 x at hm
  change kpNumberFieldAdelicProjection C.datum m' = kpSignMatrix K 0 at hm'
  rw [← hm, ← hm', kpRootPowerLift_eq C.datum coefficient_pow_eq_one] at hw
  have h := kpRankTwoGaussInducingCharacter_powerCoroot C.datum hχ x (hκ x)
  exact h.symm.trans (congrArg _ (Subtype.ext hw.symm))

end Langlands.KazhdanPatterson
