import Langlands.JacquetLanglands.TransferInputs.EllipticNormReduction
import Langlands.JacquetLanglands.TransferInputs.SteinbergEllipticCharacter

/-! # The constant elliptic character from division-side orthogonality -/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory MeasureTheory.Measure TopologicalSpace
open Langlands.BaseChange (hasCharacterValue_mul_left_of_scalar isRegularElliptic_center_mul)

universe u uV

attribute [local instance] generalLinear_t2Space generalLinear_locallyCompactSpace
  generalLinear_totallyDisconnectedSpace

section ConstantCharacter

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]

private theorem unitaryCentralCharacter_eq_one_of_const_elliptic
    {π : Representation ℂ (GeneralLinear n F) V} {hπ : IsAdmissible π}
    (c : UnitaryCentralCharacter π) {g : GeneralLinear n F} (hg : IsRegularElliptic g)
    {b : ℂ} (hb : b ≠ 0)
    (hval : ∀ x, IsRegularElliptic x → HasCharacterValue π hπ x b) : c.character = 1 := by
  ext z
  change (c.character z : ℂ) = 1
  have htranslate := hasCharacterValue_mul_left_of_scalar (hval g hg) (c.acts z)
  have hz := htranslate.unique (hval _ (isRegularElliptic_center_mul hg z))
  apply mul_right_cancel₀ hb
  simpa only [one_mul] using hz

end ConstantCharacter

set_option maxHeartbeats 1600000 in
/-- Elliptic orthogonality determines the nonzero constant of a square-integrable
character by comparison with the Steinberg character. -/
theorem ellipticConstant_eq_steinbergSign_of_orthogonality
    (horth : DivisionEllipticOrthogonalityStatement.{u, uV})
    (hS : SteinbergEllipticCharacterStatement.{u, uV})
    (F D : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
    [TopologicalSpace D] [IsModuleTopology F D]
    {n : ℕ} (hn : Module.finrank F D = n ^ 2) (hnpos : 0 < n)
    {V : Type uV} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ (GeneralLinear n F) V)
    (hπ : IsSquareIntegrable π) (hirr : π.IsIrreducible) {β : ℂ} (hβ : β ≠ 0)
    (hval : ∀ g, IsRegularElliptic g → HasCharacterValue π hπ.isAdmissible g β) :
    β = (-1) ^ (n - 1) := by
  classical
  have := units_isTopologicalGroup F D
  obtain ⟨St, hSt, hStirr, hStval⟩ := hS F n hnpos
  let s : ℂ := (-1) ^ (n - 1)
  have hs : s ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  obtain ⟨g', hg'⟩ := exists_isRegular F D
  obtain ⟨g, hg⟩ := exists_corresponds_of_finrank F D hn g' hg'
  obtain ⟨m, hm⟩ := exists_isHaarMeasure_centralQuotient F n
  obtain ⟨cπ, _⟩ := (hπ m).2
  obtain ⟨cSt, _⟩ := (hSt m).2
  have hchar : cπ.character = cSt.character :=
    (unitaryCentralCharacter_eq_one_of_const_elliptic cπ hg.1 hβ hval).trans
      (unitaryCentralCharacter_eq_one_of_const_elliptic cSt hg.1 hs hStval).symm
  let Q := Dˣ ⧸ Subgroup.center Dˣ
  let : CompactSpace Q := compactSpace_divisionCentralQuotient F D
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  let P : PositiveCompacts Q :=
    { carrier := Set.univ
      isCompact' := isCompact_univ
      interior_nonempty' := by rw [interior_univ]; exact Set.univ_nonempty }
  let ν : Measure Q := Measure.haarMeasure P
  have hν : ν Set.univ = 1 := Measure.haarMeasure_self (K₀ := P)
  obtain ⟨p, hp, _, _, hpint⟩ := horth F D n hn ν π St.representation hπ hSt hirr hStirr
    cπ cSt hchar (fun _ => β) (fun _ => s) (fun x => hval x.val x.property)
    (fun x => hStval x.val x.property)
  obtain ⟨U, _, hU, hUν⟩ := divisionRegularQuotientOpenConull F D
  have hAE : ∀ᵐ x ∂ν, p x = β * star s := by
    filter_upwards [mem_ae_iff.mpr (hUν ν)] with x hx
    obtain ⟨y', rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, hy⟩ := exists_corresponds_of_finrank F D hn y' ((hU y').mp hx)
    exact hp y y' hy
  have hint : (∫ x, p x ∂ν) = β * star s := by
    rw [integral_congr_ae hAE, integral_const, Measure.real, hν, ENNReal.toReal_one, one_smul]
  rw [hint, hν, ENNReal.toReal_one] at hpint
  have hprod : β * star s = 1 := by
    by_cases h : Nonempty (π.Equiv St.representation)
    · simpa only [ite_eq_left h, Complex.ofReal_one] using hpint
    · have hz : β * star s = 0 := by simpa only [ite_eq_right h, Complex.ofReal_zero] using hpint
      exact False.elim ((mul_ne_zero hβ (star_ne_zero.mpr hs)) hz)
  have hstar : star s = s := by simp [s]
  have hss : star s * s = 1 := by
    rw [hstar]
    change ((-1 : ℂ) ^ (n - 1)) * (-1) ^ (n - 1) = 1
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  calc
    β = β * (star s * s) := by rw [hss, mul_one]
    _ = s := by rw [← mul_assoc, hprod, one_mul]

end Langlands.JacquetLanglands
