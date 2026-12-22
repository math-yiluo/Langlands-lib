import Langlands.Endoscopy.CoTempered.MixedOrderedModel
import Langlands.Endoscopy.CoTempered.MixedSegmentRows
import Langlands.Representation.Classification.TadicBlockSteinberg
import Langlands.Representation.Classification.MoeglinWaldspurgerListCut
import Langlands.Representation.Classification.SegmentHeadDecreasingSocle
import Langlands.Representation.Classification.SegmentSpecialConstituentExistenceProof
import Langlands.Representation.Classification.SegmentZelevinskyConstituentExistenceProof

/-! # The swapped base as the segment socle -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MixedOperators
open _root_.CategoryTheory GeneralLinear Langlands.Classification Langlands.Derivative
open Langlands.LocalFactor CommonClosure PadicField.TopologicalData
open Langlands.Classification.TadicBlockSteinberg
universe u v
set_option maxHeartbeats 1800000

variable {p : ℕ} [Fact p.Prime] {K : PadicField.{u} p} {T : K.TopologicalData}
    (Δ : T.Segment.{max u v,u})

/-- Multisegment of the one-point segments of `Δ`, obtained by centered twists
of the midpoint. -/
def memberLabel : T.Multisegment.{max u v,u} :=
  spehSegmentMultisegment (T.singletonSegment (Δ.base.twist (((Δ.length : ℝ) - 1) / 2))) Δ.length

theorem memberLabel_centered (ρ : T.CuspidalDatum.{max u v,u}) {d : ℕ} (hd : 0 < d) :
    memberLabel (tadicCenteredSegment ρ d hd 0) =
      spehSegmentMultisegment (T.singletonSegment ρ) d := by
  simp [memberLabel, tadicCenteredSegment, CuspidalDatum.twist_twist]

theorem memberLabel_degree : (memberLabel Δ).degree = Δ.degree := by
  rw [memberLabel, spehSegmentMultisegment_degree, singletonSegment_degree]
  rfl

section Down
variable (A : letI := T.topology
    SupercuspidalRep.{u,max u v} (F := K.Carrier) (n := Δ.rank))

private theorem label_down :
    (downDatum Δ.base A Δ.length).multisegment = memberLabel Δ := by
  apply congrArg (fun f : Fin Δ.length → T.Segment.{max u v,u} =>
    (List.ofFn f : Multiset T.Segment.{max u v,u}))
  funext i
  change downSegments Δ.base Δ.length i = (T.singletonSegment
    (Δ.base.twist (((Δ.length : ℝ) - 1) / 2))).twist (((Δ.length : ℝ) - 1) / 2 - (i : ℕ))
  simp only [downSegments, singletonSegment, Segment.twist, CuspidalDatum.twist_twist]
  congr 2
  have hi : (i : ℕ) < Δ.length := i.isLt
  rw [Nat.cast_sub (by omega : (i : ℕ) ≤ Δ.length - 1), Nat.cast_sub Δ.length_pos,
    Nat.cast_one]
  ring

private theorem heads_down (hA : Δ.base.IsRepresentedBy A) :
    (downDatum Δ.base A Δ.length).HasSegmentHeads := by
  let := T.topology
  intro i
  let k := ((Δ.length - 1 - (i : ℕ) : ℕ) : ℝ)
  let B := SupercuspidalRep.twist (T.determinantPowerCharacter Δ.rank k)
    (T.isOpen_ker_determinantPowerCharacter Δ.rank k)
    (T.ker_determinant_le_ker_determinantPowerCharacter Δ.rank k) A
  have hB : (Δ.base.twist k).IsRepresentedBy B := by
    change B.isoClass = T.supercuspidalClassRealPowerTwist Δ.rank k Δ.base.cls
    rw [← show A.isoClass = Δ.base.cls from hA]
    rfl
  exact MoeglinWaldspurger.Derivation.singleton_isSegmentHead (Δ.base.twist k) B hB

/-- The entire decreasing induction realizes the ordered model of the point label. -/
theorem ordered_down (hA : Δ.base.IsRepresentedBy A) : letI := T.topology
    OrderedModel (memberLabel Δ) (T.segmentInducedDown A.obj Δ.length Δ.rank_pos) := by
  let := T.topology
  exact ⟨downDatum Δ.base A Δ.length, label_down Δ A, downDatum_isPrecedenceOrdered _ _ _,
    heads_down Δ A hA, ⟨downDatumInducedIso Δ.base A Δ.length⟩⟩

end Down

/-- Identify the given representation by the strong head of decreasing induction. -/
theorem socle_of_memberLabel {n : ℕ} {X : letI := T.topology
    SmoothRep.{0,u,max u v} ℂ (GeneralLinear n K.Carrier)} (h : n = Δ.degree)
    (hx : (memberLabel Δ).IsLanglandsHead X) : letI := T.topology
    T.IsSegmentSocle Δ ((generalLinearRankCast T h).obj X) := by
  let := T.topology
  subst n
  obtain ⟨Y,⟨A,hA,hs⟩,hy⟩ := segmentZelevinskyConstituentExistence.{u,max u v} K T Δ
  obtain ⟨ey⟩ := (hy A hA).nonempty_headEquiv
  obtain ⟨ex⟩ := ((ordered_down Δ A hA).head hx).nonempty_headEquiv
  exact ⟨A,hA,hs.of_targetEquiv (ey.symm.trans ex)⟩

/-- An actual swapped row with the point label supplies the segment model,
including a special head of exactly the same segment. -/
theorem segmentRow_of_memberLabel {F : PadicField.{u} p} {E : Extension F} {n : ℕ}
    {X : MixedSign.Space.{u,max u v} F E n} (Γ : (fieldData F E).Segment.{max u v,u})
    (h : n = Γ.degree) (hx : (memberLabel Γ).IsLanglandsHead X) :
    ∃ g : SegmentRow.{u,v} X, g.seg = Γ := by
  obtain ⟨R,hR,_⟩ := segmentSpecialConstituentExistence.{u,max u v} _ (fieldData F E) Γ
  exact ⟨⟨Γ,R,hR,h,socle_of_memberLabel Γ h hx⟩,rfl⟩

end Langlands.Endoscopy.CoTempered.MixedOperators
