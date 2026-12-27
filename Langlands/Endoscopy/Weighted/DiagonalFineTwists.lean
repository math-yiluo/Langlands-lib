import Langlands.Endoscopy.Weighted.DiagonalTraceCenters

/-! # Levi twists as characters of the degree-zero group -/


noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

variable {D : BasedDatum}

open ToralMonodromy

namespace RootInduction.DiagonalModel.FiniteLift
universe u v
variable {Γ : Type v} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] {B : R.DiagonalModel π n}
    {F E : Type u} [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (U : B.FiniteLift F E x)

local notation "δ" => U.lift.descent.datumAction

open CentralProjection Multiplicative

/-- The character attached to a twist in the fixed original Levi centre. -/
def originalFine : (originalSystem D σ).center M →*
    (Multiplicative (LinearMap.ker U.globalDegree) →* ℂˣ) :=
  U.fineCenter.comp (Subgroup.inclusion R.center_le)

theorem originalFine_ker : U.originalFine.ker = U.neutral.subgroupOf ((originalSystem D σ).center M) := by
  apply Subgroup.ext
  intro κ
  exact (SetLike.ext_iff.mp U.fineCenter_ker) (Subgroup.inclusion R.center_le κ)

theorem mem_originalFine_range (χ : Multiplicative (LinearMap.ker U.globalDegree) →* ℂˣ) :
    χ ∈ U.originalFine.range ↔ ∀ c ∈ U.fineRelations M, χ (ofAdd c) = 1 := by
  constructor
  · rintro ⟨κ, rfl⟩ c hc
    let κ' := Subgroup.inclusion R.center_le κ
    have h : corootRelations (δ) M ≤
        LinearMap.ker (U.centerCharacter κ').toAdditiveRight.toIntLinearMap := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, hi, rfl⟩
      exact κ.property.2 i hi
    exact (U.fineCenter_apply κ' c).trans (h hc)
  · intro h
    obtain ⟨κ, rfl⟩ := U.fineCharacter_surjective χ
    have hk : κ.val ∈ (originalSystem D σ).center M := by
      rw [← U.global_original_center]
      refine ⟨κ.property, fun i hi => ?_⟩
      have hr : project (δ) (D.datum.coroot i) ∈ corootRelations (δ) M :=
        Submodule.subset_span ⟨i, hi, rfl⟩
      let c : LinearMap.ker U.globalDegree :=
        ⟨project (δ) (D.datum.coroot i), U.corootRelations_le_kernel le_rfl hr⟩
      exact (U.fineCharacter_apply κ c).symm.trans (h c hr)
    exact ⟨⟨κ.val, hk⟩, rfl⟩

variable {ι : Type*} [PartialOrder ι] [OrderBot ι] [OrderTop ι]
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {G : LeviSpaces ι V} {C : R.Cuts ι} (H : C.Centers G) (L : ι)

private def toRange {A B : Type*} [CommGroup A] [CommGroup B] (f : A →* B)
    {N : Subgroup A} (h : f.ker = N) : A ⧸ N ≃* f.range :=
  (QuotientGroup.quotientMulEquivOfEq h.symm).trans (QuotientGroup.quotientKerEquivRange f)

/-- The twists of the trace comparison are exactly the characters from the original centre. -/
def twistEquiv : (U.traceCenters H L).Twist ≃* U.originalFine.range :=
  toRange U.originalFine U.originalFine_ker

theorem twistEquiv_mk (z : (originalSystem D σ).center M) :
    (U.twistEquiv H L (QuotientGroup.mk z)).val = U.originalFine z := rfl

theorem twistEquiv_zeroProject (z : (originalSystem D σ).center M)
    (y : LinearMap.ker (leviDegree σ M)) :
    (U.twistEquiv H L (QuotientGroup.mk z)).val (ofAdd (U.zeroProject y)) = z.val (ofAdd y.val) :=
  U.fineCenter_zeroProject (Subgroup.inclusion R.center_le z) y

variable (A : (H.coset.lifts L).Refinement)

/-- The fine symmetry character labelling the twist of a refined lift. -/
def twistCharacter (s : A.Fine) : Multiplicative (LinearMap.ker U.globalDegree) →* ℂˣ :=
  (U.twistEquiv H L ((U.traceCenters H L).twist A s)).val

theorem twistCharacter_eq_iff (hA : A.U ≤ U.neutral) (s : A.Fine)
    (z : (originalSystem D σ).center M) :
    U.twistCharacter H L A s = U.originalFine z ↔
      ∃ u : U.neutral, QuotientGroup.mk (R.κ * (z.val * u.val)) = s.2.val.val := by
  rw [← U.twistEquiv_mk H L z, twistCharacter, Subtype.val_inj,
    (U.twistEquiv H L).injective.eq_iff]
  exact (U.traceCenters H L).twist_eq_iff A hA s z

/-- Evaluation using any representative of the refined parameter. -/
theorem twistCharacter_apply (hA : A.U ≤ U.neutral) (s : A.Fine) (t : DualTorus D)
    (ht : QuotientGroup.mk t = s.2.val.val) (y : LinearMap.ker (leviDegree σ M)) :
    R.κ (ofAdd y.val) * U.twistCharacter H L A s (ofAdd (U.zeroProject y)) = t (ofAdd y.val) := by
  let z := s.2.val.property.choose
  have he : QuotientGroup.mk (R.κ * z.val) = s.2.val.val := s.2.val.property.choose_spec
  have hmem : (R.κ * z.val)⁻¹ * t ∈ U.neutral := hA (QuotientGroup.eq.mp (he.trans ht.symm))
  let b : (originalSystem D σ).center M := ⟨(R.κ * z.val)⁻¹ * t, U.neutral_le hmem⟩
  have hb : U.originalFine b = 1 := MonoidHom.mem_ker.mp (U.originalFine_ker.symm ▸
    (show b ∈ U.neutral.subgroupOf ((originalSystem D σ).center M) from hmem))
  have hb' : b.val (ofAdd y.val) = 1 := by
    rw [← U.twistEquiv_zeroProject H L b y, U.twistEquiv_mk, hb]
    rfl
  have hz : U.twistCharacter H L A s (ofAdd (U.zeroProject y)) = z.val (ofAdd y.val) :=
    U.twistEquiv_zeroProject H L z y
  change (R.κ (ofAdd y.val) * z.val (ofAdd y.val))⁻¹ * t (ofAdd y.val) = 1 at hb'
  rw [hz]
  exact (inv_mul_eq_one.mp hb')

end RootInduction.DiagonalModel.FiniteLift
end Langlands.Endoscopy.Weighted
