import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRatio
import Langlands.Representation.RealReductive.VoganFlagChamber

/-! # Reduced directions of the restricted roots and relative lifts -/

noncomputable section
set_option autoImplicit false

open Langlands.RealReductive Set

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

namespace Langlands.RealReductive.ParabolicPair

variable (S : ParabolicPair R)
local notation "V" => Module.Dual ℝ S.splitPart

/-- Normalize a root along its positive ray using the fixed regular element. -/
def rootRay (α : V) : V := |α S.regularElement|⁻¹ • α

theorem rootRay_factor_pos {α : V} (h : S.IsRoot α) : 0 < |α S.regularElement|⁻¹ :=
  inv_pos.mpr (abs_pos.mpr (S.isRoot_apply_regularElement_ne_zero h))

theorem rootRay_pos {α : V} (h : S.IsRoot α) (X : S.splitPart) :
    0 < S.rootRay α X ↔ 0 < α X :=
  mul_pos_iff_of_pos_left (S.rootRay_factor_pos h)

theorem rootRay_abs {α : V} (h : S.IsRoot α) : |S.rootRay α S.regularElement| = 1 := by
  change abs (|α S.regularElement|⁻¹ * α S.regularElement) = 1
  rw [abs_mul, abs_of_pos (S.rootRay_factor_pos h),
    inv_mul_cancel₀ (abs_ne_zero.mpr (S.isRoot_apply_regularElement_ne_zero h))]

/-- The reduced arrangement records each oriented restricted root ray once. -/
def rootDirections : RootArrangement V where
  roots := S.rootRay '' {α | S.IsRoot α}
  finite := (S.finite_rootSpace_ne_bot.subset (fun _ h => h.2)).image _
  neg := by
    rintro _ ⟨α, h, rfl⟩
    exact ⟨-α, S.isRoot_neg h, by simp [rootRay]⟩
  reduced := by
    rintro _ _ r ⟨α, hα, rfl⟩ ⟨β, hβ, rfl⟩ h
    have hr := S.rootRay_abs hβ
    rw [h, LinearMap.smul_apply, smul_eq_mul, abs_mul, S.rootRay_abs hα, mul_one] at hr
    rcases le_total 0 r with hp | hn
    · rw [abs_of_nonneg hp] at hr
      exact Or.inl (h.trans (by rw [hr, one_smul]))
    · rw [abs_of_nonpos hn] at hr
      exact Or.inr (h.trans (by rw [show r = -1 by linarith, neg_one_smul]))

end Langlands.RealReductive.ParabolicPair

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

variable {S P Q T : ParabolicPair R}
local notation "V" => Module.Dual ℝ S.splitPart

variable (a : WeylLift S P) (b : WeylLift S Q) (c : WeylLift S T)

/-- Positive directions at the target, expressed on the common split dual. -/
def positiveDirections : Set V :=
  {α | α ∈ S.rootDirections.roots ∧ 0 < α (a.split P.regularElement)}

theorem directions_chamber : S.rootDirections.Chamber a.positiveDirections := by
  refine ⟨Module.evalEquiv ℝ S.splitPart (a.split P.regularElement), ?_, fun _ => Iff.rfl⟩
  rintro _ ⟨α, hα, rfl⟩
  exact mul_ne_zero (S.rootRay_factor_pos hα).ne'
    (P.isRoot_apply_regularElement_ne_zero (a.inverseLift.isRoot_split hα))

theorem mem_positiveDirections {α : V} (hα : S.IsRoot α) :
    S.rootRay α ∈ a.positiveDirections ↔ 0 < α (a.split P.regularElement) :=
  (and_iff_right (show S.rootRay α ∈ S.rootDirections.roots from ⟨α, hα, rfl⟩)).trans
    (S.rootRay_pos hα _)

/-- For a triple of relative lifts, the chamber criterion is exactly
absence of cancellation for the two successive integrals. -/
theorem between_iff_noCancellation :
    a.positiveDirections ∩ c.positiveDirections ⊆ b.positiveDirections ↔
      (a.ratio b).NoCancellation (b.ratio c) := by
  constructor
  · intro h β hβ
    have hr := b.isRoot_split hβ.1.1
    have hn := S.isRoot_neg hr
    rcases (P.isRoot_apply_regularElement_ne_zero
      ((a.ratio b).isRoot_split hβ.1.1)).lt_or_gt with hl | hg
    · have hp := h (a := S.rootRay (-(b.split.symm.dualMap β)))
        ⟨(a.mem_positiveDirections hn).mpr (neg_pos.mpr hl),
          (c.mem_positiveDirections hn).mpr (neg_pos.mpr hβ.2)⟩
      have he := neg_pos.mp ((b.mem_positiveDirections hn).mp hp)
      change β (b.split.symm (b.split Q.regularElement)) < 0 at he
      rw [b.split.symm_apply_apply] at he
      exact (hβ.1.2.not_gt he).elim
    · exact hg
  · rintro h _ ⟨⟨⟨α, hα, rfl⟩, ha⟩, -, hc⟩
    have hr := b.inverseLift.isRoot_split hα
    apply (b.mem_positiveDirections hα).mpr
    rcases (Q.isRoot_apply_regularElement_ne_zero hr).lt_or_gt with hl | hg
    · have hi : -(b.split.dualMap α) ∈ (b.ratio c).inversions := by
        refine ⟨⟨Q.isRoot_neg hr, neg_pos.mpr hl⟩, ?_⟩
        change -(α (b.split (b.split.symm (c.split T.regularElement)))) < 0
        rw [b.split.apply_symm_apply]
        exact neg_neg_of_pos ((S.rootRay_pos hα _).mp hc)
      have he := h _ hi
      change 0 < -(α (b.split (b.split.symm (a.split P.regularElement)))) at he
      rw [b.split.apply_symm_apply] at he
      exact (((S.rootRay_pos hα _).mp ha).not_gt (neg_pos.mp he)).elim
    · exact hg

/-- A single crossing puts all inverted roots, including possible
multiples, on the line of the crossed direction. -/
theorem inversions_of_cross {α : V}
    (he : b.positiveDirections = RootArrangement.cross a.positiveDirections α)
    (β : Module.Dual ℝ P.splitPart) (hβ : β ∈ (a.ratio b).inversions) :
    β ∈ ℝ ∙ (a.split.dualMap α) := by
  let γ := a.split.symm.dualMap β
  have hr : S.IsRoot γ := a.isRoot_split hβ.1.1
  have ha : S.rootRay γ ∈ a.positiveDirections := by
    apply (a.mem_positiveDirections hr).mpr
    change 0 < β (a.split.symm (a.split P.regularElement))
    rw [a.split.symm_apply_apply]
    exact hβ.1.2
  have hb : S.rootRay γ ∉ b.positiveDirections :=
    fun h => hβ.2.not_gt ((b.mem_positiveDirections hr).mp h)
  have heq : S.rootRay γ = α := by
    by_contra hn
    rw [he] at hb
    exact hb (Or.inr ⟨ha, hn⟩)
  rw [← heq, ParabolicPair.rootRay, map_smul,
    Submodule.span_singleton_smul_eq (isUnit_iff_ne_zero.mpr (S.rootRay_factor_pos hr).ne')]
  have hγ : a.split.dualMap γ = β := by
    apply LinearMap.ext
    intro X
    exact congrArg β (a.split.symm_apply_apply X)
  rw [hγ]
  exact Submodule.mem_span_singleton_self _

/-- The same split data with a different choice of positive roots. -/
def chamberLift (S : ParabolicPair R) (X : S.splitPart) : WeylLift S (S.lexChamber X) where
  rep := 1
  levi := ContinuousMulEquiv.refl _
  split := LinearEquiv.refl _ _
  conjM _ := by rw [inv_one, one_mul, mul_one]; rfl
  conjA _ := by rw [inv_one, one_mul, mul_one]; rfl

theorem exists_chamberLift {U : Set V} (h : S.rootDirections.Chamber U) :
    ∃ X, (chamberLift S X).positiveDirections = U := by
  obtain ⟨f, hf, hu⟩ := h
  obtain ⟨X, rfl⟩ := (Module.evalEquiv ℝ S.splitPart).surjective f
  refine ⟨X, Set.ext fun α => ?_⟩
  rw [hu]
  apply and_congr_right
  rintro ⟨β, hβ, rfl⟩
  have hn : β X ≠ 0 := by
    intro hz
    apply hf (S.rootRay β) ⟨β, hβ, rfl⟩
    change |β S.regularElement|⁻¹ * β X = 0
    rw [hz, mul_zero]
  change 0 < S.rootRay β (S.lexChamber X).regularElement ↔ 0 < S.rootRay β X
  refine (S.rootRay_pos hβ (S.lexChamber X).regularElement).trans
    ((S.lexChamber_positive X hβ).trans (Iff.trans ?_ (S.rootRay_pos hβ X).symm))
  simp only [hn, false_and, or_false]

/-- Labels include all pairs reached by compact lifts from the fixed source. -/
structure CompactLabel (S : ParabolicPair R) where
  pair : ParabolicPair R
  lift : WeylLift S pair
  compact : lift.rep ∈ R.maximalCompact

def labeling (S : ParabolicPair R) : S.rootDirections.Labeling (CompactLabel S) where
  pos i := i.lift.positiveDirections
  chamber i := i.lift.directions_chamber
  neighbor i _ ha hw := by
    obtain ⟨X, he⟩ := exists_chamberLift (i.lift.directions_chamber.cross ha hw)
    exact ⟨⟨_, chamberLift S X, R.maximalCompact.one_mem⟩, he⟩

theorem adjacent_traceDual {i j : CompactLabel S} (h : (labeling S).Adjacent i j) :
    ∃ (α : Module.Dual ℝ i.pair.splitPart) (H : i.pair.splitPart),
      H ≠ 0 ∧ i.pair.IsTraceDual α H ∧
        ∀ β ∈ (i.lift.ratio j.lift).inversions, β ∈ ℝ ∙ α := by
  obtain ⟨γ, hγ, -, he⟩ := h
  obtain ⟨H, hH⟩ := i.pair.exists_isTraceDual_of_linearForm (i.lift.split.dualMap γ)
  refine ⟨_, H, ?_, hH, i.lift.inversions_of_cross j.lift he⟩
  intro hz
  have hzero := hH i.pair.regularElement
  rw [hz, Submodule.coe_zero, traceForm_zero_left] at hzero
  exact hγ.2.ne hzero

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
