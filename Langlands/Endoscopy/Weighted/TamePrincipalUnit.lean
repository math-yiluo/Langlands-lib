import Langlands.Endoscopy.Weighted.TameGradingProof
import Langlands.Endoscopy.Weighted.TameRootStage
import Langlands.Endoscopy.Weighted.RootLeading

/-! # Principal units of the framed tame extension -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open LocalGalois.Separable Geometry.Building

universe u v

/-- Matching the graded term of one is equivalent to being congruent to one
at strictly positive depth. Only the additive reduction maps enter here. -/
theorem GradedField.sameGradedTerm_one_iff {K k : Type*} [Field K] [Field k]
    (P : GradedField K k) (x : K) :
    SameGradedTerm P P x 1 ↔ 0 < P.val (x - 1) := by
  constructor
  · intro h
    have h1 : (1 : K) ∈ P.piece 0 := (P.mem_piece _ _).mpr (by simp)
    have hx : x ∈ P.piece 0 := (P.mem_piece _ _).mpr (by rw [h.1]; simp)
    have hred : P.reduce 0 (⟨x, hx⟩ - ⟨1, h1⟩) = 0 := by
      rw [map_sub, h.2 0 hx h1, sub_self]
    simpa using (P.ker_reduce 0 _).mp hred
  · intro h
    have he : P.val x = P.val 1 := P.val.map_eq_of_lt_sub (by simpa using h)
    refine ⟨he, fun r hx h1 => sub_eq_zero.mp ?_⟩
    rw [← map_sub, P.ker_reduce]
    exact lt_of_le_of_lt (by simpa using (P.mem_piece r 1).mp h1) h

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F}

local notation "Ω" => SeparableClosure F
local notation "ν" => LocalField.algebraicExtensionAddValuation F Ω
local notation "vₛ" => sepClosureValuation F

namespace TameFrame

variable (B : TameFrame A)

/-- Principal units in the tame field, as the inverse image of the principal
units of the separable closure. -/
def principalUnits : Subgroup B.tameFieldˣ :=
  (sepClosureIntegers F).principalUnitGroup.comap (Units.map B.tameField.val.toMonoidHom)

theorem mem_principalUnits_iff (x : B.tameFieldˣ) :
    x ∈ B.principalUnits ↔ vₛ (x.val.val - 1) < 1 :=
  ((vₛ).isEquiv_valuation_valuationSubring.lt_one_iff_lt_one (x := x.val.val - 1)).symm

include A in
private theorem exponent_unit {n : ℕ} (hn : n.Coprime (ringChar k)) :
    IsUnit (n : sepClosureIntegers F) := by
  have hp : (ringChar k).Prime := CharP.prime_ringChar k
  have hd := (hp.coprime_iff_not_dvd.mp hn.symm)
  simpa using (A.isUnit_natCast hd).map (fixedFieldIntegerInclusion F)

private theorem pow_inj {n : ℕ} (hn : n.Coprime (ringChar k))
    (x y : B.tameFieldˣ) (hx : x ∈ B.principalUnits) (hy : y ∈ B.principalUnits)
    (hxy : x ^ n = y ^ n) : x = y := by
  apply Units.ext
  apply Subtype.ext
  apply eq_of_principal_pow_eq (exponent_unit (A := A) hn) _
    ((B.mem_principalUnits_iff x).mp hx) ((B.mem_principalUnits_iff y).mp hy)
  exact congrArg (fun a : B.tameFieldˣ => a.val.val) hxy

/-- The uniquely determined principal root in the separable closure is fixed
by the fixing subgroup of the tame field. It has the original depth. -/
theorem exists_principal_pow {n : ℕ} (hn : n.Coprime (ringChar k))
    (x : B.tameFieldˣ) (hx : x ∈ B.principalUnits) :
    ∃ y : B.tameFieldˣ, y ∈ B.principalUnits ∧ y ^ n = x ∧
      vₛ (y.val.val - 1) = vₛ (x.val.val - 1) := by
  have hu := exponent_unit (A := A) hn
  have hx' := (B.mem_principalUnits_iff x).mp hx
  obtain ⟨a, ha, hv⟩ := exists_principal_root hu hx'
  have hp : vₛ (a - 1) < 1 := hv.trans_lt hx'
  have hmem : a ∈ B.tameField := by
    rw [← InfiniteGalois.fixedField_fixingSubgroup B.tameField,
      IntermediateField.mem_fixedField_iff]
    intro σ hσ
    apply eq_of_principal_pow_eq hu _ _ hp
    · rw [← map_pow, ha]
      exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ x.val.val x.val.property
    · rw [← map_one σ, ← map_sub]
      exact (value_eq_of_addValue_eq F
        (LocalField.algebraicExtensionAddValuation_invariant F Ω σ (a - 1))).trans_lt hp
  have ha0 : (⟨a, hmem⟩ : B.tameField) ≠ 0 := by
    intro h
    have h0 : a = 0 := congrArg Subtype.val h
    simp [h0] at hp
  refine ⟨Units.mk0 ⟨a, hmem⟩ ha0, (B.mem_principalUnits_iff _).mpr hp,
    Units.ext (Subtype.ext ?_), hv⟩
  exact ha

/-- Prime-to-residue-characteristic powering is an automorphism on principal units. -/
def principalPowEquiv {n : ℕ} (hn : n.Coprime (ringChar k)) :
    B.principalUnits ≃* B.principalUnits :=
  MulEquiv.ofBijective (powMonoidHom n) (by
    constructor
    · intro x y h
      exact Subtype.ext (B.pow_inj hn x.val y.val x.property y.property
        (congrArg Subtype.val h))
    · intro x
      obtain ⟨y, hy, he, -⟩ := B.exists_principal_pow hn x.val x.property
      exact ⟨⟨y, hy⟩, Subtype.ext he⟩)

@[simp] theorem principalPowEquiv_apply {n : ℕ} (hn : n.Coprime (ringChar k))
    (x : B.principalUnits) : B.principalPowEquiv hn x = x ^ n := rfl

end TameFrame

namespace TameGrading

variable {B : TameFrame A} (P : TameGrading B)

/-- A principal unit has the graded term of the identity in any tame grading. -/
theorem mem_principalUnits_iff (x : B.tameFieldˣ) :
    x ∈ B.principalUnits ↔ SameGradedTerm P.graded P.graded x.val 1 := by
  rw [B.mem_principalUnits_iff, GradedField.sameGradedTerm_one_iff, ← ratToRealTop_lt_iff,
    ratToRealTop_zero]
  have e : ratToRealTop (P.graded.val (x.val - 1)) = ν (x.val.val - 1) := P.val_eq _
  rw [e, ← map_one vₛ, ← AddValuation.map_one ν]
  rw [lt_iff_not_ge, lt_iff_not_ge]
  exact (not_congr (LocalField.logAdditiveValuation_le_iff vₛ (LocalField.localLogScale F)
    (LocalField.localLogScale_pos F) (x.val.val - 1) 1)).symm

/-- A unit with graded term one admits a unique root with graded term one
for every exponent prime to the residue characteristic. -/
theorem existsUnique_principal_pow {n : ℕ} (hn : n.Coprime (ringChar k))
    (x : B.tameFieldˣ) (hx : SameGradedTerm P.graded P.graded x.val 1) :
    ∃! y : B.tameFieldˣ, SameGradedTerm P.graded P.graded y.val 1 ∧ y ^ n = x := by
  have hx' := (P.mem_principalUnits_iff x).mpr hx
  obtain ⟨y, hy, he, -⟩ := B.exists_principal_pow hn x hx'
  refine ⟨y, ⟨(P.mem_principalUnits_iff y).mp hy, he⟩, fun z hz => ?_⟩
  exact B.pow_inj hn z y ((P.mem_principalUnits_iff z).mpr hz.1) hy (hz.2.trans he.symm)

end TameGrading
end Langlands.Endoscopy.Weighted
