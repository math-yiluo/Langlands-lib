import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallCoordinates
import Langlands.Representation.RealReductive.InductionInStagesSections
import Langlands.Representation.RealReductive.ParabolicInductionCongruence
import Langlands.Representation.RealReductive.ParabolicRefinementStructureProof
import Langlands.Representation.Archimedean.CoverOppositeModularIntegrability

/-! # Opposite charts from parabolic refinement -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.Archimedean Function
open _root_.MeasureTheory
open scoped Pointwise
open private rho_of_same_nilradical from
  Langlands.Representation.RealReductive.ParabolicInductionCongruence
open private oppositePair_oppositePair from
  Langlands.Representation.Archimedean.CoverOppositeModularIntegrability

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q L : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart}
  {T : ParabolicPair L.zeroLevi}

/-- The same parabolic as the refinement, allowing a different regular element. -/
structure Refines (Q L : ParabolicPair R) (T : ParabolicPair L.zeroLevi) : Prop where
  split : (L.refinement T).splitPart = Q.splitPart
  nil : (L.refinement T).nilradical = Q.nilradical

namespace Refines

variable (h : Refines Q L T)

include h in
theorem radical_eq : radical Q = (L.refinement T).nilradicalSubgroup := by
  rw [radical, Q.coverN_id]
  unfold ParabolicPair.nilradicalSubgroup
  rw [h.nil]

include h in
theorem inner {n : L.zeroLeviSubgroup} (hn : n ∈ T.nilradicalSubgroup) : n.val ∈ radical Q := by
  rw [h.radical_eq]
  exact L.map_nilradicalSubgroup_le_refinement T ⟨n, hn, rfl⟩

include h in
theorem outer : L.nilradicalSubgroup ≤ radical Q := by
  rw [h.radical_eq]
  exact L.nilradicalSubgroup_le_refinement T

/-- The inclusion of the inner split component. -/
def splitIn (X : T.splitPart) : Q.splitPart :=
  LinearEquiv.ofEq _ _ h.split (L.refinementSplitEquiv T (X, 0))

theorem coe_splitIn (X : T.splitPart) : (h.splitIn X : 𝔸) = X := by
  change (L.refinementSplitEquiv T (X, 0) : 𝔸) = _
  rw [L.coe_refinementSplitEquiv, Submodule.coe_zero, add_zero]

theorem rho_splitIn (X : T.splitPart) : Q.rho (h.splitIn X) = T.rho X := by
  rw [← rho_of_same_nilradical h.split h.nil]
  exact L.rho_refinement_left T X

theorem split_exp (X : T.splitPart) :
    (T.splitPartExp X).val.val = Q.coverA (MonoidHom.id G) (h.splitIn X) := by
  rw [T.coe_splitPartExp, L.coe_zeroLevi_exp, Q.coverA_id]
  exact congrArg R.exp (Subtype.ext (h.coe_splitIn X).symm)

include h in
theorem inner_zero {m : L.zeroLeviSubgroup} (hm : m ∈ T.zeroLeviSubgroup) :
    m.val ∈ Q.coverM (MonoidHom.id G) := by
  rw [Q.coverM_id, ← ParabolicPair.zeroLeviSubgroup_eq_of_splitPart_eq h.split]
  exact L.coe_mem_refinement_zeroLeviSubgroup T hm

include h in
theorem represents {U : ParabolicPair L.zeroLevi} (h' : Refines P L U) (hw : w.rep = 1)
    (z : w.domain) : ∃ n : T.nilradicalSubgroup,
      Quotient.mk _ (⟨n.val.val, h.inner n.property⟩ : radical Q) = z := by
  induction z using Quotient.inductionOn with
  | h u =>
    have hu := (SetLike.ext_iff.mp h.radical_eq u.val).mp u.property
    change u.val ∈ ((L.refinement T).nilradicalSubgroup : Set G) at hu
    rw [L.refinement_nilradicalSubgroup T] at hu
    obtain ⟨_, ⟨y, hy, rfl⟩, n, hn, e⟩ := hu
    refine ⟨⟨y, hy⟩, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    change w.rep⁻¹ * (u.val * y.val⁻¹) * (w.rep⁻¹)⁻¹ ∈ radical P
    rw [hw, inv_one, inv_one, one_mul, mul_one, ← e]
    apply h'.outer
    change y.val * n * y.val⁻¹ ∈ L.nilradicalSubgroup
    simpa only [Subgroup.coe_inv, inv_inv] using L.inv_mul_mul_mem_nilradicalSubgroup y⁻¹ hn

private theorem cartan_mem {n : L.zeroLeviSubgroup} (hn : n ∈ T.nilradicalSubgroup) :
    L.zeroLevi.cartan n ∈ T.oppositePair.nilradicalSubgroup := by
  rw [← T.coverNbar_id]
  apply cartan_radical
  rw [radical, T.coverN_id]
  exact hn

variable (h' : Refines P L T.oppositePair) (hw : w.rep = 1)
  (hH : ∀ X : T.splitPart, (X : 𝔸) ∈ ℝ ∙ (H : 𝔸))

include hw in
theorem split_transport (X : T.splitPart) : w.split (h.splitIn X) = h'.splitIn X := by
  apply Subtype.ext
  rw [w.split_eq_ad, hw, inv_one, R.ad_one, h.coe_splitIn, h'.coe_splitIn]

set_option maxHeartbeats 800000 in
/-- Use the zero Levi of the coarser parabolic as the group for unfolding. -/
def chart (h : Refines Q L T) (h' : Refines P L T.oppositePair) (hw : w.rep = 1)
    (hH : ∀ X : T.splitPart, (X : 𝔸) ∈ ℝ ∙ (H : 𝔸)) : OppositeChart w H T where
  ι := ⟨L.zeroLeviSubgroup.subtype, continuous_subtype_val⟩
  compact k := (SetLike.ext_iff.mp L.zeroLevi_maximalCompact k.val).mp k.property
  forward n := h.inner n.property
  backward n := h'.inner (cartan_mem n.property)
  levi z := by
    let t : T.leviSubgroup := ⟨z.val.val, z.property⟩
    let X := T.splitCoord t
    refine ⟨⟨_, h.inner_zero (T.zeroLeviPart t).property⟩, h.splitIn X, ?_, ?_, ?_⟩
    · rw [← h.split_exp]
      exact congrArg Subtype.val (T.zeroLeviPart_mul_splitPartExp t).symm
    · rw [h.split_transport h' hw]
      obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hH X)
      exact Submodule.mem_span_singleton.mpr ⟨r, Subtype.ext (hr.trans (h'.coe_splitIn X).symm)⟩
    · rw [h.split_transport h' hw, h.rho_splitIn, h'.rho_splitIn, T.rho_oppositePair, neg_add_cancel]

theorem cartan (n : L.zeroLeviSubgroup) : (L.zeroLevi.cartan n).val = R.cartan n.val := by
  apply R.toUnits_injective
  rw [← L.zeroLevi_toUnits_apply, L.zeroLevi.toUnits_cartan, R.toUnits_cartan]
  rfl

theorem onto : Surjective (h.chart h' hw hH).forwardClass := h.represents h' hw

theorem onto_reverse : Surjective (h.chart h' hw hH).backwardClass := by
  intro z
  obtain ⟨m, rfl⟩ := h'.represents h (w := w.inverseLift) (by simp [WeylLift.inverseLift, hw]) z
  have hm := cartan_mem (T := T.oppositePair) m.property
  rw [oppositePair_oppositePair] at hm
  refine ⟨⟨_, hm⟩, congrArg (Quotient.mk _) (Subtype.ext ?_)⟩
  exact congrArg (fun x : L.zeroLeviSubgroup => x.val) (L.zeroLevi.cartan_cartan m.val)

theorem coordinates [MeasurableSpace T.nilradicalSubgroup] [MeasurableSpace w.domain]
    [MeasurableSpace w.inverseLift.domain] {μ₀ : Measure T.nilradicalSubgroup}
    {μ : Measure w.domain} {η : Measure w.inverseLift.domain}
    (hf : MeasurePreserving (h.chart h' hw hH).forwardClass μ₀ μ)
    (hb : MeasurePreserving (h.chart h' hw hH).backwardClass μ₀ η) :
    (h.chart h' hw hH).Coordinates μ₀ μ η :=
  ⟨fun n => cartan n.val, h.onto h' hw hH, h.onto_reverse h' hw hH, hf, hb⟩

end Refines

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
