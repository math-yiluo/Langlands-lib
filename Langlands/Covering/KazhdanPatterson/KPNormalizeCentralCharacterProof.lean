import Langlands.Covering.KazhdanPatterson.KPNormalizeCentralCharacterStatement
import Langlands.Covering.KazhdanPatterson.AmbientCentralCharacterTwist
import Langlands.KTheory.HilbertNormResidueLocalLawsProof
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof
import Langlands.Representation.Unitary.CentralUnitarizer
import Langlands.Weil.Representation.ContinuityProof

/-! # Determinant twists normalizing genuine central characters -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant scalar)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open Langlands.Plancherel (fieldOrderUnits fieldOrderUnits_ker fieldOrderUnits_isLocallyConstant)
open GaloisCohomology (UnitsModPow mem_unitsPow)
open scoped NNReal

attribute [local instance] trivialCoefficientAction

universe u

variable {F : Type u} [Field F] {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

private abbrev coverDeterminant : σ.Extension →* Fˣ := determinant.comp (projection σ)

private theorem coverDeterminant_surjective (hr : 0 < r) :
    Function.Surjective (coverDeterminant σ) := by
  intro a
  let i : Fin r := ⟨0, hr⟩
  refine ⟨sectionMap σ (diagonalUnits (Pi.mulSingle i a)), ?_⟩
  change determinant (projection σ (sectionMap σ (diagonalUnits (Pi.mulSingle i a)))) = a
  rw [projection_sectionMap, determinant_diagonalUnits, diagonalDeterminant_apply, Fintype.prod_pi_mulSingle']

private theorem diagonalUnits_scalar (a : Fˣ) : diagonalUnits (fun _ : Fin r => a) = scalar a := by
  apply Units.ext
  change Matrix.diagonal (fun _ : Fin r => (a : F)) = Matrix.scalar (Fin r) (a : F)
  rfl

private abbrev ambientCenter := Subgroup.center σ.Extension
private abbrev coveredTorus := leviPreimage (BlockShape.singletons r) σ
private abbrev torusCenter := Subgroup.center (coveredTorus σ)

private theorem center_projects_to_scalar (z : ambientCenter σ) :
    ∃ a : Fˣ, projection σ z.val = scalar a := by
  have h := σ.right_mem_center z.property
  rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at h
  obtain ⟨a, ha⟩ := h
  exact ⟨a, ha.symm⟩

private def ambientToTorusCenter : ambientCenter σ →* torusCenter σ := by
  have hT : ambientCenter σ ≤ coveredTorus σ := by
    intro x hx
    obtain ⟨a, ha⟩ := center_projects_to_scalar σ ⟨x, hx⟩
    refine ⟨BlockShape.singletonLevi F (fun _ => a), ?_⟩
    rw [leviEmbedding_singletonLevi_eq_diagonalUnits, diagonalUnits_scalar]
    exact ha.symm
  exact (Subgroup.inclusion hT).codRestrict _ fun z => by
    apply Subgroup.mem_center_iff.mpr
    intro t
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp z.property t.val

variable [ValuativeRel F]

private theorem mem_unitGroup_of_integral_unit {a : Fˣ}
    (ha : a ∈ (FML.ringOfIntegers F).toSubmonoid.units) : a ∈ FML.unitGroup F := by
  let v := ValuativeRel.valuation F
  have h₁ : v (a : F) ≤ 1 := ha.1
  have h₂ : v ((a⁻¹ : Fˣ) : F) ≤ 1 := ha.2
  rw [Units.val_inv_eq_inv_val, map_inv₀] at h₂
  have hp : 0 < v (a : F) := pos_iff_ne_zero.mpr ((map_ne_zero v).mpr a.ne_zero)
  exact (Valuation.mem_unitGroup_iff F v a).mpr (le_antisymm h₁ ((inv_le_one₀ hp).mp h₂))

private theorem diag_mem_integral_of_units (a : Fin r → Fˣ) (ha : ∀ i, a i ∈ FML.unitGroup F) :
    diagonalUnits a ∈ GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F) := by
  have hEntry (b : Fin r → Fˣ) (hb : ∀ i, b i ∈ FML.unitGroup F) (i j : Fin r) :
      diagonalUnits b i j ∈ FML.ringOfIntegers F := by
    rw [GeneralLinear.Iwasawa.diagonalUnits_val, Matrix.diagonal_apply]
    split
    · have h := (Valuation.mem_unitGroup_iff F (ValuativeRel.valuation F) (b i)).mp (hb i)
      exact h.le
    · exact (FML.ringOfIntegers F).zero_mem
  refine (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr ⟨hEntry a ha, ?_⟩
  rw [← map_inv]
  exact hEntry a⁻¹ (fun i => (FML.unitGroup F).inv_mem (ha i))

variable [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem unit_mem_of_pow_mem {m : ℕ} (hm : m ≠ 0) {a : Fˣ}
    (ha : a ^ m ∈ FML.unitGroup F) : a ∈ FML.unitGroup F := by
  rw [← fieldOrderUnits_ker F, MonoidHom.mem_ker, map_pow] at ha
  rw [← fieldOrderUnits_ker F, MonoidHom.mem_ker]
  exact (pow_eq_one_iff_left hm).mp ha

private theorem exists_detCharacter_extend (hr : 0 < r) (U : OpenSubgroup Fˣ)
    (N : Subgroup σ.Extension) (θ : N →* ℂˣ)
    (hθ : ∀ x : N, coverDeterminant σ x.val ∈ U → θ x = 1) :
    ∃ χ : Fˣ →* ℂˣ, Continuous χ ∧ (∀ x : N, χ (coverDeterminant σ x.val) = θ x) ∧
      ∀ a ∈ U, χ a = 1 := by
  let d := coverDeterminant σ
  let J := U.toSubgroup.comap d
  have hJ (g h : σ.Extension) : g * h * g⁻¹ * h⁻¹ ∈ J := by
    change d (g * h * g⁻¹ * h⁻¹) ∈ U
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (d g) (d h),
      mul_inv_cancel_right, mul_inv_cancel]
    exact U.one_mem
  obtain ⟨ψ, hψ, hU⟩ := CommutatorTwistModel.exists_extend_character J N hJ θ hθ
  have hker : d.ker ≤ ψ.ker := by
    intro x hx
    apply MonoidHom.mem_ker.mpr
    apply hU
    change d x ∈ U
    rw [MonoidHom.mem_ker.mp hx]
    exact U.one_mem
  let χ := d.liftOfSurjective (coverDeterminant_surjective σ hr) ⟨ψ, hker⟩
  have hχ (x : σ.Extension) : χ (d x) = ψ x :=
    MonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _
  have hc : ∀ a ∈ U, χ a = 1 := by
    intro a ha
    obtain ⟨x, rfl⟩ := coverDeterminant_surjective σ hr a
    exact (hχ x).trans (hU x ha)
  refine ⟨χ, Langlands.Weil.continuous_of_open_kernel χ ?_, fun x => (hχ x.val).trans (hψ x), hc⟩
  exact Subgroup.isOpen_mono (H₁ := U.toSubgroup) (fun a ha => MonoidHom.mem_ker.mpr (hc a ha)) U.isOpen

variable [NeZero n] (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v)

private theorem at_cover (hr : 0 < r) (hskew : ∀ a b, H b a = (H a b)⁻¹)
    (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a) :
    KPNormalizeCentralCharacterAtCover σ D hn H c hA hσ := by
  intro hD
  let _ : TopologicalSpace σ.Extension := D.topology
  intro ε ω _ _ hω
  let d := coverDeterminant σ
  let Z := ambientCenter σ
  let N := Z ⊓ D.lift.range
  let ν := (ω.comp (ambientToTorusCenter σ)).comp (Subgroup.inclusion (inf_le_left : N ≤ Z))
  have hν (x : N) (hx : d x.val ∈ localFieldUnitPowers n hn) : ν⁻¹ x = 1 := by
    have hxdet : x.val ∈ determinantPowerPreimage σ n := hx
    obtain ⟨a, b, ha, hb⟩ := exists_scalar_power_of_mem_center_of_det n σ H c hσ hr hskew hn hA hrad
      x.property.1 hxdet
    obtain ⟨k, hk⟩ := x.property.2
    have hkval : k.val = scalar a :=
      (D.projects k).symm.trans ((congrArg (projection σ) hk).trans ha)
    have hki : k.val ∈ GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F) := by
      rw [← hD.1]
      exact k.property
    have hda := mem_unitGroup_of_integral_unit (determinant_mem_unitSubgroup (FML.ringOfIntegers F) hki)
    rw [hkval, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hda
    have haU : a ∈ FML.unitGroup F := unit_mem_of_pow_mem hr.ne' hda
    have hbU : b ∈ FML.unitGroup F := unit_mem_of_pow_mem (NeZero.ne n) (hb.symm ▸ haU)
    let t : Fin r → Fˣ := fun _ => b
    have htk : diagonalUnits (t ^ n) = k.val := by
      rw [hkval, ← diagonalUnits_scalar]
      congr 1
      funext i
      exact hb
    have he : kpTorusPowerSection σ H c n hA hσ t =
        ambientToTorusCenter σ ⟨x.val, x.property.1⟩ := by
      apply Subtype.ext
      apply Subtype.ext
      change sectionMap σ (diagonalUnits (t ^ n)) = x.val
      rw [htk, ← hD.2.1 k ⟨t ^ n, htk.symm⟩, hk]
    change (ω (ambientToTorusCenter σ ⟨x.val, x.property.1⟩))⁻¹ = 1
    rw [← he, hω t (fun _ => hbU), inv_one]
  obtain ⟨χ₀, hχ₀c, hχ₀N, _⟩ := exists_detCharacter_extend σ hr (localFieldUnitPowers n hn) N ν⁻¹ hν
  let ω₀ := ω * kpTorusCentralDeterminantCharacter σ χ₀
  have hω₀ : IsKPNormalizedCentralCharacter σ D ω₀ := by
    intro z hz hzi
    have e := hχ₀N ⟨z.val.val, hz, hzi⟩
    change χ₀ (d z.val.val) = (ω z)⁻¹ at e
    change ω z * χ₀ (d z.val.val) = 1
    rw [e, mul_inv_cancel]
  let U : OpenSubgroup Fˣ := ⟨FML.unitGroup F, by
    rw [← fieldOrderUnits_ker F]
    exact (fieldOrderUnits_isLocallyConstant F).isOpen_fiber 1⟩
  have hNormUnit (z : Z) (hz : d z.val ∈ U) : ‖(ω₀ (ambientToTorusCenter σ z) : ℂ)‖ = 1 := by
    obtain ⟨a, ha⟩ := center_projects_to_scalar σ z
    change determinant (projection σ z.val) ∈ FML.unitGroup F at hz
    rw [ha, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin] at hz
    have haU := unit_mem_of_pow_mem hr.ne' hz
    have haK : scalar a ∈ D.base := by
      change scalar a ∈ D.base.toSubgroup
      rw [hD.1, ← diagonalUnits_scalar]
      exact diag_mem_integral_of_units _ (fun _ => haU)
    let k : D.base := ⟨scalar a, haK⟩
    let y := D.lift k
    let b := z.val * y⁻¹
    have hb : b ∈ (projection σ).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, D.projects k, ha, mul_inv_cancel]
    have hbZ : b ∈ Z := σ.ker_projection_le_center hb
    have hby : b * y = z.val := inv_mul_cancel_right _ _
    have hyZ : y ∈ Z := by
      have hy : y = b⁻¹ * z.val := by rw [← hby, inv_mul_cancel_left]
      rw [hy]
      exact Z.mul_mem (Z.inv_mem hbZ) z.property
    let bZ : Z := ⟨b, hbZ⟩
    let yZ : Z := ⟨y, hyZ⟩
    have hbZpow : bZ ^ n = 1 := Subtype.ext (σ.ker_projection_pow n hA b hb)
    have hbyZ : bZ * yZ = z := Subtype.ext hby
    let f := ω₀.comp (ambientToTorusCenter σ)
    have hfY : f yZ = 1 := hω₀ _ hyZ ⟨k, rfl⟩
    have hfB : (f bZ) ^ n = 1 := by rw [← map_pow, hbZpow, map_one]
    have hNB : ‖(f bZ : ℂ)‖ = 1 := by
      apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne n)).mp
      simpa only [Units.val_pow_eq_pow_val, Units.val_one, norm_pow, norm_one] using
        congrArg (fun x : ℂˣ => ‖(x : ℂ)‖) hfB
    change ‖(f z : ℂ)‖ = 1
    rw [← hbyZ, map_mul, hfY, mul_one, hNB]
  let μ : Z →* ℂˣ :=
    (positiveUnitsToComplex.comp (PositiveCharacter.normCharacter (ω₀.comp (ambientToTorusCenter σ))))⁻¹
  have hμ (z : Z) (hz : d z.val ∈ U) : μ z = 1 := by
    have h := hNormUnit z hz
    have h₁ : PositiveCharacter.normCharacter (ω₀.comp (ambientToTorusCenter σ)) z = 1 := by
      apply Units.ext
      rw [PositiveCharacter.normCharacter_apply, Units.val_one, ← NNReal.coe_eq_one, coe_nnnorm]
      exact h
    change (positiveUnitsToComplex
      (PositiveCharacter.normCharacter (ω₀.comp (ambientToTorusCenter σ)) z))⁻¹ = 1
    rw [h₁, map_one, inv_one]
  obtain ⟨χ₁, hχ₁c, hχ₁Z, hχ₁U⟩ := exists_detCharacter_extend σ hr U Z μ hμ
  refine ⟨χ₀ * χ₁, hχ₀c.mul hχ₁c, ?_, ?_⟩
  · intro z hz hzi
    obtain ⟨k, hk⟩ := hzi
    have hki : k.val ∈ GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F) := by
      rw [← hD.1]
      exact k.property
    have hdz : d z.val.val ∈ U := by
      change determinant (projection σ z.val.val) ∈ FML.unitGroup F
      rw [← hk, D.projects k]
      exact mem_unitGroup_of_integral_unit (determinant_mem_unitSubgroup (FML.ringOfIntegers F) hki)
    have h := hω₀ z hz ⟨k, hk⟩
    change ω z * χ₀ (d z.val.val) = 1 at h
    change ω z * (χ₀ (d z.val.val) * χ₁ (d z.val.val)) = 1
    rw [hχ₁U _ hdz, mul_one, h]
  · intro z hz
    have he := hχ₁Z ⟨z.val.val, hz⟩
    change χ₁ (d z.val.val) = μ ⟨z.val.val, hz⟩ at he
    change ‖((ω z * (χ₀ (d z.val.val) * χ₁ (d z.val.val)) : ℂˣ) : ℂ)‖ = 1
    have hμz : μ ⟨z.val.val, hz⟩ =
        (positiveUnitsToComplex (PositiveCharacter.normCharacter ω₀ z))⁻¹ := rfl
    have hω₀z : ω z * χ₀ (d z.val.val) = ω₀ z := rfl
    rw [← mul_assoc, he, hω₀z, hμz, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      PositiveCharacter.norm_positiveUnitsToComplex, PositiveCharacter.normCharacter_apply,
      coe_nnnorm]
    exact mul_inv_cancel₀ (norm_ne_zero_iff.mpr (ω₀ z).ne_zero)

private theorem hilbertSymbol_laws (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) :
    (∀ a b, H b a = (H a b)⁻¹) ∧ (∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ w : Fˣ, w ^ n = a) := by
  let s := KTheory.hilbertNormResiduePairing hζ
  have hskew (a b : Fˣ) : s b a = (s a b)⁻¹ :=
    eq_inv_of_mul_eq_one_right (KTheory.hilbertNormResidue_mul_swap hζ a b)
  have hrad (a : Fˣ) : (∀ b, s a b = 1) ↔ ∃ w : Fˣ, w ^ n = a := by
    constructor
    · intro ha
      let q := KTheory.pairingOnUnitPowerQuotient n s
      have hq : Function.Injective q := (KTheory.hilbertNormResidue_localLaws hζ).2.1
      have hqa : q (a : UnitsModPow F n) = 1 :=
        QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun b => ha b)
      exact mem_unitsPow.mp ((QuotientGroup.eq_one_iff a).mp ((map_eq_one_iff q hq).mp hqa))
    · rintro ⟨w, rfl⟩ b
      rw [map_pow, MonoidHom.pow_apply]
      exact Subtype.ext (s w b).property
  rcases hH with rfl | rfl
  · exact ⟨hskew, hrad⟩
  · exact ⟨fun a b => congrArg Inv.inv (hskew a b), fun a => by
      simpa only [s, MonoidHom.inv_apply, inv_eq_one] using hrad a⟩

/-- The determinant twist normalizes the unramified central character and
    makes it unitary on the ambient center. -/
theorem kpNormalizeCentralCharacter : KPNormalizeCentralCharacterStatement.{u} := by
  intro F _ _ _ _ r n _ hζ hn H hH c hc ψ _ hr _
  dsimp only
  intro D hσ
  obtain ⟨hskew, hrad⟩ := hilbertSymbol_laws H hζ hH
  exact at_cover _ D hn H c _ hσ hr hskew hrad

end Langlands.KazhdanPatterson
