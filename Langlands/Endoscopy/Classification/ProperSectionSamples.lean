import Langlands.Endoscopy.Classification.ProperKernelCosets
import Langlands.Endoscopy.Classification.ProperCriterion

/-! # One kernel indicator and a joint sample of section differences -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet HarmonicAnalysis
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p q : B.Presentation x}

namespace ProperLevel

variable (C : R.ProperLevel p q)

/-- At any common level the two tests are intrinsic to the operators. -/
theorem tests_iff_descent (d : R.ActionLaws q) :
    C.Tests ↔ R.Descent q ∧ R.SectionsAgree p q := by
  refine ⟨fun h => ⟨d.descent h.kernel,h.agree⟩,?_⟩
  rintro ⟨h,agree⟩
  constructor
  · intro n j
    simp only [column, properValues, LinearMap.pi_apply, h.kernel_word]
  · intro b e he j
    let f := (C.basis e).test j
    simp only [column, properValues, LinearMap.pi_apply, wordDistribution_apply]
    apply agree b f.val
    intro hO
    refine B.S.support_of_component (s := q.component (q.classWord b)) (f := f.val) ?_ hO
    exact fun y hy => f.property y (fun h => hy (h.trans (he hO)))

/-- A basis coset on either side at the prescribed level. -/
abbrev Sample := Σ e : ZMod 2, Fin (C.basis e).n

/-- Measure the differences only on the allowed components. The other
coordinates in each column are set to zero. -/
def difference (s : C.Sample) (b : (B.P x).family.Full) : ℂ :=
  if B.C.kind (B.P x).group = .evenO →
      s.1 = (B.P x).family.det (q.component (q.classWord b)) then
    C.column s.1 s.2 (.inr (false,b)) - C.column s.1 s.2 (.inr (true,b))
  else 0

/-- A spanning list may be redundant. Its length bound covers the union
of the two sides. -/
structure Selection where
  n : ℕ
  sample : Fin n → C.Sample
  bound : n ≤ Nat.card (B.P x).family.Full
  spans : ∀ s, C.difference s ∈ Submodule.span ℂ (Set.range (C.difference ∘ sample))

open private LocalGroup.CosetBasis.select from Langlands.Endoscopy.Classification.ComponentCosets

theorem select_samples : Nonempty C.Selection := by
  have : Finite (B.P x).family.Full := Finite.of_surjective _ (Submodule.mkQ_surjective _)
  let _ := Fintype.ofFinite (B.P x).family.Full
  obtain ⟨n,a,hi,hs⟩ := LocalGroup.CosetBasis.select C.difference
  refine ⟨⟨n,a,?_,?_⟩⟩
  · simpa only [Fintype.card_fin,Module.finrank_fintype_fun_eq_card,Nat.card_eq_fintype_card]
      using hi.fintype_card_le_finrank
  · intro s
    rw [hs]
    exact Submodule.subset_span ⟨s,rfl⟩

variable {C}

/-- The kernel test is the normalized subgroup indicator at this same
level, independently of the selected cosets. -/
def Selection.Checks (A : C.Selection) : Prop :=
  R.kernelDefect q ((B.group x).indicator C.level C.compact) = 0 ∧
  ∀ j, C.difference (A.sample j) = 0

theorem Selection.checks_iff (A : C.Selection) (d : R.ActionLaws q) : A.Checks ↔ C.Tests := by
  constructor
  · rintro ⟨hk,h⟩
    have le : Submodule.span ℂ (Set.range (C.difference ∘ A.sample)) ≤ ⊥ := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j,rfl⟩
      exact (Submodule.mem_bot ℂ).mpr (h j)
    have zero (s : C.Sample) : C.difference s = 0 := (Submodule.mem_bot ℂ).mp (le (A.spans s))
    have hd := (d.descent_at_level C).mpr hk
    constructor
    · intro n j
      simp only [column, properValues, LinearMap.pi_apply, hd.kernel_word]
    · intro b e he j
      have hbj := congrFun (zero ⟨e,j⟩) b
      simpa only [difference, ite_eq_left he, Pi.zero_apply, sub_eq_zero] using hbj
  · intro h
    refine ⟨(d.descent_at_level C).mp (d.descent h.kernel),?_⟩
    intro j
    funext b
    unfold difference
    split_ifs with he
    · exact sub_eq_zero.mpr (h.2 b _ he _)
    · rfl

end ProperLevel

/-- For every positive presentation, use a chosen common level and any
spanning sample of differences. Neither choice needs to be existential
in the comparison criterion. -/
theorem sectionLevels_iff_checks
    (laws : ∀ q : B.Presentation x, 0 < q.t → R.ActionLaws q)
    (levels : ∀ q : B.Presentation x, 0 < q.t → R.ProperLevel p q)
    (samples : ∀ q hq, (levels q hq).Selection) :
    R.SectionLevels p ↔ ∀ q hq, (samples q hq).Checks := by
  constructor
  · intro h q hq
    obtain ⟨C,hC⟩ := h q hq
    exact ((samples q hq).checks_iff (laws q hq)).mpr
      (((levels q hq).tests_iff_descent (laws q hq)).mpr
        ((C.tests_iff_descent (laws q hq)).mp hC))
  · exact fun h q hq => ⟨levels q hq, ((samples q hq).checks_iff (laws q hq)).mp (h q hq)⟩

end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
