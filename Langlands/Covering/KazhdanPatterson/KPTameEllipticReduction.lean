import Langlands.Covering.KazhdanPatterson.KPTameUnitReduction
import Langlands.Covering.KazhdanPatterson.KPIntegralLeviConjugator
import Langlands.Covering.KazhdanPatterson.KPRelativeUnitConjugation
import Langlands.Covering.KazhdanPatterson.KPTameLeviRelativeUnit
import Langlands.Covering.KazhdanPatterson.KPSplitTorsionStarSign
import Langlands.Covering.KazhdanPatterson.KPSplitFactorRelativeUnit
import Langlands.Covering.KazhdanPatterson.KPIntegralJordanSupport

/-! # Reduction of the nonsplit unit comparison to regular elliptic elements -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape scalar determinant)
open GeneralLinearGroup (integralSubgroup)
open Filter ValuativeRel KTheory BaseChange
open LocalField LocalClassField ClassFieldTheory.Local CharZeroLocalField
open JacquetLanglands
open scoped _root_.Topology Classical

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
local notation "Δ" => kpWeylDiscriminantFactor

open private jordan_conj from Langlands.Covering.KazhdanPatterson.KPIntegralJordanSupport
open private kp_norm_index from Langlands.Covering.KazhdanPatterson.KPTameHilbertWeight

/-- The nonsplit comparison restricted to regular elliptic elements. -/
def KPTameEllipticUnit (L : Type) [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [CharZero L] (n : ℕ) : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (g s u : GeneralLinear d L) (x : Lˣ),
    IsTopologicalJordanDecomposition (residueChar L) g s u →
    s ∈ integralSubgroup (Fin d) (valuation L).integer →
    u ∈ integralSubgroup (Fin d) (valuation L).integer →
    IsRegularElliptic g → IsRegularSemisimple (g ^ n) → IsRegularSemisimple u →
    s.val ^ n = algebraMap L _ x → valuation L (x : L) = 1 → (¬ ∃ y : L, y ^ n = x) →
    ∀ χ : Lˣ →* ℂˣ, χ.ker = normSubgroup L (KummerNorm.radicalField L n (x : L)) →
      (∀ y : Lˣ, valuation L (y : L) = 1 → χ y = 1) →
      RelativeUnitComparison (integralSubgroup (Fin d) (valuation L).integer) g u
        (χ.comp determinant) ((Δ u : ℂ) * (if Even n then ((kpStarSign g : ℤ) : ℂ) else 1)) (Δ g)

/-- In the tame range the elliptic case suffices in all ranks. -/
def KPTameEllipticReduction (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ) [NeZero n] : Prop :=
  n.Coprime (residueChar F) → (primitiveRoots n F).Nonempty →
    KPTameEllipticUnit F n → KPTameNonsplitUnit F n

variable {F : Type} [Field F] {r n : ℕ} (B : BlockShape r)
local notation "ι" => B.leviEmbedding F

private theorem scalar_block (s : B.Levi F) (x : Fˣ) (hs : ι s ^ n = scalar x)
    (i : Fin B.length) : (s i).val ^ n = algebraMap F _ x := by
  rw [← map_pow] at hs
  ext a b
  have h := congrArg (fun y : GeneralLinear r F => y (B.index i a) (B.index i b)) hs
  rw [BlockShape.leviEmbedding_apply_same, Pi.pow_apply, Units.val_pow_eq_pow_val] at h
  rw [h]
  change Matrix.diagonal (fun _ => (x : F)) (B.index i a) (B.index i b) =
    Matrix.diagonal (fun _ => (x : F)) a b
  simp only [Matrix.diagonal_apply, (B.index i).injective.eq_iff]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]

omit [CharZero F] in
private theorem jordan_block (g s u : B.Levi F) {p : ℕ}
    (h : IsTopologicalJordanDecomposition p (ι g) (ι s) (ι u)) (i : Fin B.length) :
    IsTopologicalJordanDecomposition p (g i) (s i) (u i) := by
  obtain ⟨hg, hc, ⟨m, hm, hpm, hs⟩, hu⟩ := h
  have hi := B.leviEmbedding_injective F
  have hg' : g = s * u := hi (by rw [map_mul, hg])
  have hc' : s * u = u * s := hi (by rw [map_mul, map_mul, hc.eq])
  have hs' : s ^ m = 1 := hi (by rw [map_pow, hs, map_one])
  refine ⟨congrFun hg' i, congrFun hc' i, ⟨m, hm, hpm, ?_⟩, ?_⟩
  · simpa only [Pi.pow_apply, Pi.one_apply] using congrFun hs' i
  have hlim : Tendsto (fun j : ℕ => B.leviInParabolic F (u ^ (p ^ j))) atTop (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    simpa only [BlockShape.leviInParabolic_val, map_pow, Subgroup.coe_pow, Subgroup.coe_one] using hu
  have hcont : Continuous fun y => B.leviProjection F y i :=
    (continuous_apply i).comp (B.leviProjectionContinuous F).continuous
  simpa only [Function.comp_def, BlockShape.leviProjection_section, Pi.pow_apply, map_one,
    Pi.one_apply] using (hcont.tendsto 1).comp hlim

private theorem multiplier_product (g : B.Levi F) (hn : n.Coprime (residueChar F))
    (hr : IsRegularSemisimple (ι g ^ n))
    (hg : ∀ i, g i ∈ TwistedVanDijk.integralGL F (B.size i)) :
    (∏ i, if Even n then ((kpStarSign (g i) : ℤ) : ℂ) else 1) =
      if Even n then ((kpStarSign (ι g) : ℤ) : ℂ) else 1 := by
  by_cases he : Even n
  · have h₂ : valuation F (2 : F) = 1 := by
      have hp := hn.symm.of_dvd_right (even_iff_two_dvd.mp he)
      simpa using valuation_natCast_eq_one F ((residueChar_prime F).coprime_iff_not_dvd.mp hp)
    have hd (i : Fin B.length) : valuation F (determinant (g i) : F) = 1 :=
      (mem_unitGroup_iff_valuation _).1 ((mem_unitGroup_iff_mem_ringOfIntegers _).2
        (determinant_mem_unitSubgroup _ (hg i)))
    simp only [he, ↓reduceIte, kpStarSign_levi_of_unit B g h₂ he hr hd, Units.coe_prod, Int.cast_prod]
  · simp [he]

set_option maxHeartbeats 2400000 in
theorem kpTameEllipticReduction [NeZero n] : KPTameEllipticReduction F n := by
  intro hn hζ hell r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro hr g s u x hj hs hu hgn hur hx hv hx' χ hker hχ
    by_cases he : IsRegularElliptic g
    · exact hell r hr g s u x hj hs hu he hgn hur hx hv hx' χ hker hχ
    have hg := kp_regular_of_power hgn
    obtain ⟨B, t, hB, ht, hc⟩ := kpIntegralLeviConjugator hr g hg he
    obtain ⟨S, hS, hSi⟩ := hc s hs (hj.1.symm ▸ ((Commute.refl s).mul_left hj.2.1.symm))
    obtain ⟨U, hU, hUi⟩ := hc u hu (hj.1.symm ▸ (hj.2.1.mul_left (Commute.refl u)))
    let G := S * U
    have hG : t * g * t⁻¹ = B.leviEmbedding F G := by
      change MulAut.conj t g = B.leviEmbedding F (S * U)
      rw [hj.1, map_mul, map_mul, MulAut.conj_apply, MulAut.conj_apply, hS, hU]
    have hj' := jordan_conj hj t
    rw [MulAut.conj_apply, MulAut.conj_apply, MulAut.conj_apply, hS, hU, hG] at hj'
    have hSn : B.leviEmbedding F S ^ n = scalar x := by
      have hsc : s ^ n = scalar x := Units.ext (by rw [Units.val_pow_eq_pow_val]; exact hx)
      rw [← hS, ← MulAut.conj_apply, ← map_pow, hsc, MulAut.conj_apply,
        ← Matrix.GeneralLinearGroup.scalar_commute, mul_inv_cancel_right]
    have hGn : IsRegularSemisimple (B.leviEmbedding F G ^ n) := by
      rw [← hG, ← MulAut.conj_apply, ← map_pow, MulAut.conj_apply]
      simpa only [inv_inv] using (isRegularSemisimple_conj_iff t⁻¹ _).mpr hgn
    have hUr : IsRegularSemisimple (B.leviEmbedding F U) := by
      rw [← hU]
      simpa only [inv_inv] using (isRegularSemisimple_conj_iff t⁻¹ _).mpr hur
    let : χ.ker.FiniteIndex := by
      let E := KummerNorm.radicalField F n (x : F)
      let : IsAbelianGalois F E := isAbelianGalois_radicalField hζ x
      constructor
      rw [hker, kp_norm_index F E]
      exact Module.finrank_pos.ne'
    have hp := kpTameLeviRelativeUnit B G U χ hχ (kp_regular_of_power hGn) hUr
      (fun i => if Even n then ((kpStarSign (G i) : ℤ) : ℂ) else 1) (by
        intro i
        rw [← map_pow] at hGn
        exact ih (B.size i) (hB i) (B.positive i) (G i) (S i) (U i) x
          (jordan_block B G S U hj' i) (hSi i) (hUi i)
          (by simpa only [Pi.pow_apply] using isRegularSemisimple_block B hGn i)
          (isRegularSemisimple_block B hUr i) (scalar_block B S x hSn i) hv hx' χ hker hχ)
    rw [multiplier_product B G hn hGn (fun i => mul_mem (hSi i) (hUi i)), ← hG, ← hU] at hp
    have hcomp := kpRelativeUnitConjugation _ g u t (χ.comp determinant) _ _ hp
    rw [MonoidHom.comp_apply, hχ _ ht, Units.val_one, mul_one] at hcomp
    have hd (a : GeneralLinear r F) : Δ (t * a * t⁻¹) = Δ a := by
      simpa only [inv_inv] using kpWeylDiscriminantFactor_conj t⁻¹ a
    have hsig : kpStarSign (t * g * t⁻¹) = kpStarSign g := by
      simpa only [inv_inv] using kpStarSign_conj t⁻¹ g
    rwa [hd, hd, hsig] at hcomp

end Langlands.KazhdanPatterson
