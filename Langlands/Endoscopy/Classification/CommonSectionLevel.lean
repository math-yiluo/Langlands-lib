import Langlands.Endoscopy.Classification.ProperSectionSamples
import Langlands.Endoscopy.Classification.FinitePresentations

/-! # Testing all proper sections at a single compact open subgroup -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet HarmonicAnalysis HarmonicAnalysis.HomogeneousFunctions.Renard
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p q : B.Presentation x}

/-- One normalized subgroup indicator and one finite set of coset representatives
for all positive presentations of the fixed key. -/
def SectionChecks (R : D.Operators) (p : B.Presentation x) (V : OpenSubgroup (B.group x).X)
    (hv : IsCompact (V : Set (B.group x).X)) (S : Finset (B.group x).X) : Prop :=
  ∀ q : B.Presentation x, 0 < q.t →
    R.kernelDefect q ((B.group x).indicator V hv) = 0 ∧
    ∀ a ∈ S, ∀ b, B.S.Support (B.P x) (q.component (q.classWord b)) (cosetTest V hv a) →
      R.sectionValue p b (cosetTest V hv a) = R.sectionValue q b (cosetTest V hv a)

theorem SectionLevels.checks (h : R.SectionLevels p)
    (laws : ∀ q : B.Presentation x, 0 < q.t → R.ActionLaws q)
    (V : OpenSubgroup (B.group x).X) (hv : IsCompact (V : Set (B.group x).X)) (S) :
    R.SectionChecks p V hv S := by
  intro q hq
  obtain ⟨C,hC⟩ := h q hq
  obtain ⟨d,agree⟩ := (C.tests_iff_descent (laws q hq)).mp hC
  exact ⟨by rw [d.defect_zero,LinearMap.zero_apply],fun _ _ b => agree b _⟩

namespace ProperLevel

variable {C : R.ProperLevel p q} (A : C.Selection)

def Selection.points : Finset (B.group x).X :=
  Finset.univ.image fun j => (C.basis (A.sample j).1).point (A.sample j).2

theorem Selection.card_points : A.points.card ≤ Nat.card (B.P x).family.Full := by
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_univ,Fintype.card_fin]
  exact A.bound

theorem Selection.of_points {S : Finset (B.group x).X} (hs : A.points ⊆ S)
    (h : R.SectionChecks p C.level C.compact S) (hq : 0 < q.t) : A.Checks := by
  refine ⟨(h q hq).1,?_⟩
  intro j
  have hj := hs (Finset.mem_image.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  funext b
  unfold difference
  split_ifs with he
  · apply sub_eq_zero.mpr
    simp only [column, properValues, LinearMap.pi_apply, wordDistribution_apply]
    apply (h q hq).2 _ hj b
    intro hO
    let f := (C.basis (A.sample j).1).test (A.sample j).2
    refine B.S.support_of_component (s := q.component (q.classWord b)) (f := f.val) ?_ hO
    exact fun y hy => f.property y (fun e => hy (e.trans (he hO)))
  · rfl

open private finite_index from Langlands.Endoscopy.Classification.ProperLevel

private abbrev Bases (R : D.Operators) (p q : B.Presentation x)
    (V : OpenSubgroup (B.group x).X) (hv : IsCompact (V : Set (B.group x).X)) :=
  ∀ e : ZMod 2, LocalGroup.CosetBasis (H := B.group x) (R.properValues p q) e V hv

private theorem common_bases (R : D.Operators) (p : B.Presentation x)
    (U : OpenSubgroup (B.group x).X) (s : Finset (B.Presentation x)) :
    ∃ L : OpenSubgroup (B.group x).X, L ≤ U ∧ IsCompact (L : Set (B.group x).X) ∧
      ∀ V : OpenSubgroup (B.group x).X, V ≤ L → ∀ hv : IsCompact (V : Set (B.group x).X),
        ∀ q ∈ s, Nonempty (Bases R p q V hv) := by
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨C,hC⟩ := exists_inside R p p U
    exact ⟨C.level,hC,C.compact,fun _ _ _ _ h => (Finset.notMem_empty _ h).elim⟩
  | @insert q s _ ih =>
    obtain ⟨L,hL,_,b⟩ := ih
    have := finite_index q
    obtain ⟨L₀,h₀,_,b₀⟩ := LocalGroup.CosetBasis.exists_level (H := B.group x)
      (R.properValues p q) 0 L
    obtain ⟨L₁,h₁,hc,b₁⟩ := LocalGroup.CosetBasis.exists_level (H := B.group x)
      (R.properValues p q) 1 L₀
    refine ⟨L₁,h₁.trans (h₀.trans hL),hc,?_⟩
    intro V hV hv z hz
    rcases Finset.mem_insert.mp hz with rfl | h
    · refine ⟨fun e => Classical.choice ?_⟩
      have dichotomy : ∀ d : ZMod 2, d = 0 ∨ d = 1 := by decide
      rcases dichotomy e with rfl | rfl
      · exact b₀ V (hV.trans h₁) hv
      · exact b₁ V hV hv
    exact b V (hV.trans (h₁.trans h₀)) hv z h

end ProperLevel

/-- Below an arbitrary initial level, every sufficiently small compact open
subgroup works for the entire set of presentations. The sample may vary with
the subgroup. Every enlargement of the sample also suffices. -/
theorem common_section_checks (ss : SemisimpleParameters K) (pres : ∀ y, B.Presents y)
    (R : D.Operators) (p : B.Presentation x)
    (laws : ∀ q : B.Presentation x, 0 < q.t → R.ActionLaws q)
    (U : OpenSubgroup (B.group x).X) :
    ∃ L : OpenSubgroup (B.group x).X, L ≤ U ∧ L ≤ (B.group x).identity ∧
      IsCompact (L : Set (B.group x).X) ∧
      ∀ V : OpenSubgroup (B.group x).X, V ≤ L → ∀ hv : IsCompact (V : Set (B.group x).X),
        ∃ S : Finset (B.group x).X,
          S.card ≤ Nat.card (B.Presentation x) * Nat.card (B.P x).family.Full ∧
          ∀ S' : Finset (B.group x).X, S ⊆ S' →
            (R.SectionLevels p ↔ R.SectionChecks p V hv S') := by
  have := Presentation.finite_presentations (x := x) ss pres
  let _ := Fintype.ofFinite (B.Presentation x)
  obtain ⟨L,hL,hc,bs⟩ := ProperLevel.common_bases R p (U ⊓ (B.group x).identity) Finset.univ
  refine ⟨L,hL.trans inf_le_left,hL.trans inf_le_right,hc,?_⟩
  intro V hV hv
  let C (q : B.Presentation x) : R.ProperLevel p q :=
    ⟨V,hv,Classical.choice (bs V hV hv q (Finset.mem_univ q))⟩
  let A := fun q => Classical.choice (C q).select_samples
  refine ⟨Finset.univ.biUnion (fun q => (A q).points),?_,?_⟩
  · rw [Nat.card_eq_fintype_card (α := B.Presentation x),← Finset.card_univ]
    exact Finset.card_biUnion_le_card_mul _ _ _ (fun q _ => (A q).card_points)
  intro S' hS
  refine ⟨fun h => h.checks laws V hv S',?_⟩
  intro h q hq
  refine ⟨C q, ((A q).checks_iff (laws q hq)).mp ((A q).of_points ?_ h hq)⟩
  exact fun _ ha => hS (Finset.mem_biUnion.mpr ⟨q,Finset.mem_univ _,ha⟩)

end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
