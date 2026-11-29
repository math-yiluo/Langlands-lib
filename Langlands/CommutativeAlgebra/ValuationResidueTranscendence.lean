import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Valuation.ValuationSubring

/-! # Transcendence degrees of residue fields under valuation restriction -/

universe u

open IsLocalRing MvPolynomial

noncomputable section

namespace Langlands.CommutativeAlgebra

variable {K L : Type u} [Field K] [Field L] (B : ValuationSubring L) (f : K →+* L)

/-- The restriction of the field embedding to the two valuation rings. -/
def valuationComapHom : B.comap f →+* B :=
  (f.comp (B.comap f).subtype).codRestrict B.toSubring fun a ↦ a.property

instance : IsLocalHom (valuationComapHom B f) where
  map_nonunit a ha := by
    have hv : B.valuation (f (a : K)) = 1 := (B.valuation_eq_one_iff _).mp ha
    have ha0 : (a : K) ≠ 0 := by
      intro he
      simp [he] at hv
    have hinv : (a : K)⁻¹ ∈ B.comap f := by
      change f (a : K)⁻¹ ∈ B
      rw [← B.valuation_le_one_iff, map_inv₀, map_inv₀, hv, inv_one]
    exact .of_mul_eq_one ⟨(a : K)⁻¹, hinv⟩ (Subtype.ext (mul_inv_cancel₀ ha0))

variable [Algebra K L]

local notation "A" => (B.comap (algebraMap K L))
local notation "j" => valuationComapHom B (algebraMap K L)

/-- The residue field embedding associated to the restriction of a valuation. -/
abbrev valuationComapResidueAlgebra : Algebra (ResidueField A) (ResidueField B) :=
  (ResidueField.map j).toAlgebra

/-- Lifts of an algebraically independent family in the residue field remain
algebraically independent over the smaller fraction field. -/
theorem algebraicIndependent_of_valuationComap_residue {ι : Type u} (a : ι → B)
    (ha : let : Algebra (ResidueField A) (ResidueField B) := valuationComapResidueAlgebra B
      AlgebraicIndependent (ResidueField A) (residue B ∘ a)) :
    AlgebraicIndependent K (fun i ↦ (a i : L)) := by
  classical
  let : Algebra (ResidueField A) (ResidueField B) := valuationComapResidueAlgebra B
  apply algebraicIndependent_iff.mpr
  intro p hp
  by_contra hp0
  obtain ⟨d, hd, hmax⟩ := p.support.exists_max_image
    (fun e ↦ (A).valuation (p.coeff e)) (support_nonempty.mpr hp0)
  have hd0 : p.coeff d ≠ 0 := mem_support_iff.mp hd
  have hval (e : ι →₀ ℕ) : (A).valuation (p.coeff e) ≤ (A).valuation (p.coeff d) := by
    by_cases he : e ∈ p.support
    · exact hmax e he
    · have he0 : p.coeff e = 0 := not_ne_iff.mp (mt mem_support_iff.mpr he)
      rw [he0, map_zero]
      exact zero_le
  have hscaled (e : ι →₀ ℕ) : (p.coeff d)⁻¹ * p.coeff e ∈ A := by
    rw [← (A).valuation_le_one_iff, map_mul, map_inv₀, inv_mul_le_iff₀]
    · simpa using hval e
    · exact pos_iff_ne_zero.mpr ((map_ne_zero (A).valuation).mpr hd0)
  let P := C (p.coeff d)⁻¹ * p
  have hP : P ∈ Set.range (MvPolynomial.map (A).subtype) := by
    apply mem_range_map_iff_coeffs_subset.mpr
    intro s hs
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨⟨P.coeff e, ?_⟩, rfl⟩
    change ((C (p.coeff d)⁻¹ * p).coeff e) ∈ A
    rw [coeff_C_mul]
    exact hscaled e
  obtain ⟨Q, hQ⟩ := hP
  have hqd : Q.coeff d = 1 := by
    apply Subtype.ext
    have he := congrArg (fun q : MvPolynomial ι K ↦ q.coeff d) hQ
    simpa [P, coeff_map, coeff_C_mul, hd0] using he
  have hzero : eval₂ j a Q = 0 := by
    have hj : B.subtype.comp j = (algebraMap K L).comp (A).subtype := RingHom.ext fun _ ↦ rfl
    apply Subtype.val_injective
    change B.subtype (eval₂ j a Q) = B.subtype 0
    rw [map_zero, eval₂_comp_left, hj, ← eval₂_map, hQ]
    change eval₂Hom (algebraMap K L) (B.subtype ∘ a) (C (p.coeff d)⁻¹ * p) = 0
    rw [map_mul, show eval₂Hom (algebraMap K L) (B.subtype ∘ a) p = 0 from hp, mul_zero]
  have hres : aeval (residue B ∘ a) (MvPolynomial.map (residue A) Q) = 0 := by
    change eval₂ (ResidueField.map j) (residue B ∘ a) (MvPolynomial.map (residue A) Q) = 0
    rw [eval₂_map, ResidueField.map_comp_residue, ← eval₂_comp_left, hzero, map_zero]
  have he := congrArg (fun q : MvPolynomial ι (ResidueField A) ↦ q.coeff d)
    (ha.eq_zero_of_aeval_eq_zero _ hres)
  simp [coeff_map, hqd] at he

/-- For a valuation on `L` restricted to `K`, the transcendence degree of the
residue fields is bounded by the transcendence degree of `L` over `K`. -/
def ValuationResidueTranscendenceStatement : Prop :=
  ∀ {K L : Type u} [Field K] [Field L] [Algebra K L] (B : ValuationSubring L),
    let : Algebra (ResidueField (B.comap (algebraMap K L))) (ResidueField B) :=
      valuationComapResidueAlgebra B
    Algebra.trdeg (ResidueField (B.comap (algebraMap K L))) (ResidueField B) ≤ Algebra.trdeg K L

/-- Lift a transcendence basis of the residue field extension. -/
theorem valuationResidueTranscendence : ValuationResidueTranscendenceStatement.{u} := by
  classical
  intro K L _ _ _ B
  let R := B.comap (algebraMap K L)
  let : Algebra (ResidueField R) (ResidueField B) := valuationComapResidueAlgebra B
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis (ResidueField R) (ResidueField B)
  choose a ha using fun i : s ↦ residue_surjective (R := B) (i : ResidueField B)
  have h := algebraicIndependent_of_valuationComap_residue B a
    (by simpa only [Function.comp_def, ha] using hs.1)
  change Algebra.trdeg (ResidueField R) (ResidueField B) ≤ Algebra.trdeg K L
  rw [← hs.cardinalMk_eq_trdeg]
  exact h.cardinalMk_le_trdeg

end Langlands.CommutativeAlgebra
