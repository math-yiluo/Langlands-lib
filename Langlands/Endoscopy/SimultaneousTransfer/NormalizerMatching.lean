import Langlands.Endoscopy.SimultaneousTransfer.NormalizerRows
import Langlands.Endoscopy.SimultaneousTransfer.LeviChartRows

/-! # Matching rows under simultaneous source and auxiliary chart changes -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme HarmonicAnalysis QuotientIntegration
open scoped PointInstances

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {Y V : StableSpace F}

namespace LocalMatching
variable (A : LocalMatching M Y) (p : A.N.rows Y.E)

local notation "R" => NormData.consistent (A.reps p)
local notation "coef" x:max => A.N.twistRoot * A.N.extend Y.E A.A.Δ p.val (Subtype.val x) *
  (M.D.index x : ℂ)⁻¹

private theorem value (x : Regular M.α) (hx : x ∈ (R).reps) :
    A.rows.coeff p x = coef x := by
  classical
  change (∑ i ∈ (R).reps, Finsupp.single i (coef i)) x = _
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single_of_mem x hx, Finsupp.single_eq_same]
  intro y _ hy
  exact Finsupp.single_eq_of_ne hy.symm

/-- The support is the entire transversal, including when the locus is empty. -/
theorem support_eq_reps : (A.rows.coeff p).support = (R).reps := by
  classical
  ext x
  rw [Finsupp.mem_support_iff]
  constructor
  · intro h
    by_contra hx
    apply h
    change (∑ i ∈ (R).reps, Finsupp.single i (coef i)) x = 0
    rw [Finsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun i hi => Finsupp.single_eq_of_ne (by rintro rfl; exact hx hi)
  · intro hx
    rw [A.value p x hx]
    refine mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr
      ((LocalField.residueNormalizedAbsoluteValue F).pos A.N.nonzero)).ne') ?_) ?_
    · rw [NormData.extend, dite_eq_left ((R).classes.mem ⟨x, hx⟩)]
      exact Units.ne_zero _
    · have hp : 0 < M.D.index x := by
        let Q := LeftQuotient ((neutralPoints (M.D.model x).i).subgroupOf
          ((rationalTwist M.α).centralizer x.val))
        have : Finite Q := (M.D.components x).finite
        have : Nonempty Q := ⟨leftQuotientMap _ 1⟩
        exact Nat.card_pos
      apply inv_ne_zero
      exact_mod_cast hp.ne'

theorem support_classes : Weighted.MatchingRepresentatives (rationalTwist M.α) ⊤
    (A.N.locus Y.E p.val) (fun i : ↥(A.rows.coeff p).support => i.val.val) := by
  rw [A.support_eq_reps p]
  exact (R).classes

theorem coeff_on_support (x : ↥(A.rows.coeff p).support) :
    A.rows.coeff p x.val = coef x.val :=
  A.value p x.val (A.support_eq_reps p ▸ x.property)

end LocalMatching

namespace SourceLevi
variable (L : SourceLevi X M) (n : L.rationalNormalizer)
  (A : LocalMatching M Y) (a : LocalMatching M V) (U : Y.Change V)

/-- Compatibility of the two norm diagrams and factors. The extra neutral
volume comparison only concerns matches singular in the ambient group. -/
structure RowChange : Prop where
  align : (L.normalizerIso n).Aligns U.I A.N a.N
  factor : ∀ x y, TransitionCharacter.Carries U.I (L.normalizerIso n).mapEquiv x y →
    a.A.Δ y = U.C.weight x.val.1.val y.val.1.val * (X.D.ω n.val)⁻¹ * A.A.Δ x
  volume : ∀ q (y : Regular M.α), y.val ∈ a.N.locus V.E q → y ∉ L.L.regular → L.RegularVolume n y

namespace RowChange
variable [CharZero F] {L n A a U} (h : L.RowChange n A a U)

include h in
theorem paired (q : a.N.rows V.E) : ∃ p : A.N.rows Y.E, U.I.paired Y.E V.E p.val q.val := by
  obtain ⟨z, hz⟩ := U.I.mapEquiv.surjective (V.E.project q.val.val)
  obtain ⟨x, rfl⟩ := Y.E.project_surjective z
  change U.I.map (Y.E.project x) = _ at hz
  have hx : A.N.Strong (Y.E.project x) := (h.align.strong _).mpr (hz.symm ▸ q.property)
  exact ⟨⟨⟨x, Y.E.regular_of_strong A.N hx⟩, hx⟩, hz,
    A.N.target_regular Y.E.downstairs.isConnectedReductive hx⟩

variable (laws : RowLaws.{u}) (coh : X.D.Coherent)
local notation "tw" => rationalTwist M.α

private theorem cancel (b c : ℂˣ) (t : ℂ) :
    ((b * c⁻¹ : ℂˣ) : ℂ) * ((c : ℂ) * (((b⁻¹ : ℂˣ) : ℂ) * t)) = t := by
  rw [Units.val_mul, mul_assoc, ← mul_assoc ((c⁻¹ : ℂˣ) : ℂ), Units.inv_mul, one_mul,
    ← mul_assoc, Units.mul_inv, one_mul]

include h laws in
private theorem term {p : A.N.rows Y.E} {q : a.N.rows V.E}
    (pq : U.I.paired Y.E V.E p.val q.val)
    (i : ↥(A.rows.coeff p).support) (j : ↥(a.rows.coeff q).support)
    (z : rationalPoints M.G)
    (hz : (tw).conj z i.val.val = (L.normalizerChart n).point j.val.val) :
    let d := M.D.ω z * (X.D.ω n.val)⁻¹
    (∀ x, M.tests.eval i.val x = (d : ℂ) * M.tests.eval j.val ((L.normalizerChart n).act coh x)) ∧
    a.rows.coeff q j.val = (U.C.weight p.val.val q.val.val : ℂ) * (A.rows.coeff p i.val * (d : ℂ)) := by
  let r := L.regularRow n j.val
  have hr : (tw).conj z i.val.val = r.val := hz
  have moved : (L.normalizerIso n).map r.val = j.val.val := L.normalizerIso_point n _
  have hy := (a.support_classes q).mem j
  have hm : r.val ∈ A.N.locus Y.E p.val := (h.align.locus pq _).mpr (moved.symm ▸ hy)
  have hv : L.RegularVolume n j.val := by
    by_cases hj : j.val ∈ L.L.regular
    · exact L.regularVolume_common n coh ⟨j.val, hj⟩
    · exact h.volume q.val j.val hy hj
  have hΔ : a.N.extend V.E a.A.Δ q.val j.val.val =
      (U.C.weight p.val.val q.val.val : ℂ) * (((X.D.ω n.val)⁻¹ : ℂˣ) : ℂ) *
        A.N.extend Y.E A.A.Δ p.val r.val := by
    rw [NormData.extend, dite_eq_left hy, NormData.extend, dite_eq_left hm]
    exact congrArg Units.val (h.factor ⟨(p.val, r.val), hm⟩ ⟨(q.val, j.val.val), hy⟩ ⟨pq, moved⟩)
  have hconj := A.A.law p.val p.val 1
    (by rw [map_one, one_mul]; exact ⟨1, TwistedSpace.conj_one _ _⟩) z i.val.val
  rw [hr, map_one, inv_one, Units.val_one, one_mul] at hconj
  have idx : M.D.index j.val = M.D.index i.val :=
    (L.regularRow_index n j.val).symm.trans (Source.index_conj A.measures.source i.val r z hr)
  have det : a.N.twistRoot = A.N.twistRoot := by unfold NormData.twistRoot; rw [h.align.det]
  constructor
  · intro x
    have e : M.tests.eval r x = ((M.D.ω z)⁻¹ : ℂˣ).val * M.tests.eval i.val x :=
      Source.eval_conj A.measures.source M.d laws.conjugacy orbitalCharacter i.val r z hr x
    rw [L.regularRow_eval n coh j.val hv, e]
    exact (cancel _ _ _).symm
  · rw [a.coeff_on_support q j, A.coeff_on_support p i, idx, det, hΔ, hconj, Units.val_mul]
    ring

include h in
/-- Pair all rows by lifting the projected target and transporting its
rational classes. The reverse expansion away from the support uses only
the scaled change of variables. -/
theorem permutation : Nonempty (A.rows.RowPermutation a.rows ((L.normalizerChart n).act coh)
    (U.equiv laws.toDescentLaws)) := by
  classical
  choose p hp using h.paired
  choose e z hz using fun q : a.N.rows V.E => L.normalizerEquiv n
    (A.support_classes (p q)) (a.support_classes q) (h.align.locus (hp q))
  refine ⟨⟨p, fun q => U.C.weight (p q).val.val q.val.val, fun q =>
    U.eval laws.toDescentLaws _ _ (hp q), fun q => (e q).symm,
    fun q i => M.D.ω (z q ((e q).symm i)) * (X.D.ω n.val)⁻¹, ?_, ?_, ?_⟩⟩
  · intro q i
    obtain ⟨j, rfl⟩ := (e q).surjective i
    rw [Equiv.symm_apply_apply]
    exact (h.term laws coh (hp q) _ _ _ (hz q j)).1
  · intro q i
    obtain ⟨j, rfl⟩ := (e q).surjective i
    rw [Equiv.symm_apply_apply]
    exact (h.term laws coh (hp q) _ _ _ (hz q j)).2
  · intro _ i _
    obtain ⟨c, _, _, hc⟩ := L.regularRow_eval_scale n coh i
    refine ⟨Finsupp.single (L.regularRow n i) ((X.D.ω n.val : ℂ) * (c : ℂ)), fun x => ?_⟩
    rw [Finsupp.linearCombination_single, LinearMap.smul_apply, smul_eq_mul, ← hc,
      LinearEquiv.apply_symm_apply]

include h in
theorem identify : A.rows.Identification a.rows (L.weylAction coh (QuotientGroup.mk n))
    (U.equiv laws.toDescentLaws) :=
  (h.permutation laws coh).some.identification

end RowChange
end SourceLevi
end Langlands.Endoscopy.SimultaneousTransfer
