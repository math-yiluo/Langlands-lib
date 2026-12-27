import Langlands.Endoscopy.CoTempered.ComponentOpposedCharts

/-! # The identity cell for a nested parabolic -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.InductionChart
open Langlands.Aubert.Twisted Langlands.Aubert.General Induction Geometric Support Support.StableCell
open Jacquet.Localization (IsLimitOfCompactSubgroups)
universe g g' i i'

variable {G : Type g} [Group G] [TopologicalSpace G]
    {H : Subgroup G} [LocallyCompactSpace H] [NonarchimedeanGroup H] {D : IndexTwo H}
    {G' : Type g'} [Group G'] [TopologicalSpace G'] {L : Subgroup G'} {D' : IndexTwo L}
    {ι : Type i} [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
    (I O : InductionChart D D') (s : Finset ι) (X : CellData H L)

/-- Data for the identity cell, with both the parabolic and its radical
obtained by preimage from the inducing Levi. -/
structure IdentityFace : Prop where
  one : X.w = 1
  parabolic : X.R = C.P s
  le : X.R ≤ I.P
  levi : C.M s ≤ O.P
  radical : C.U s = I.refinement X.U
  point : ∀ x, X.point x = I.p (Subgroup.inclusion le x)
  scalar : ∀ x, X.scalar x = I.χ (X.point x)

namespace IdentityFace
variable {C I O s X} (f : IdentityFace C I O s X) {N : Subgroup H} (a : Opposed I O N)
include f

theorem refines : CellData.Refines C s O.P X := by
  have hl : C.M s ≤ X.R := f.parabolic.symm ▸ (C.dec s).levi_le
  refine ⟨f.parabolic.le, f.parabolic.symm ▸ (C.dec s).unipotent_le, ?_, ?_⟩
  · ext x
    change x.val ∈ X.R ↔ MulAut.conj X.w⁻¹ x.val ∈ O.P
    rw [f.one, inv_one, map_one]
    exact iff_of_true (hl x.property) (f.levi x.property)
  · intro x _
    exact f.parabolic.ge x.property

include a in
theorem radical_le : N ≤ C.U s := by
  rw [f.radical]
  intro n hn
  let x : I.P := ⟨n, a.dec.unipotent_le hn⟩
  exact (I.mem_refinement X.U x).mpr (by rw [a.radical x hn]; exact X.U.one_mem)

include a in
theorem image (S : I.Splitting) : (sourceIntersection C s O.P X.w).map O.p = X.U := by
  have hu (q : O.P) : q ∈ sourceIntersection C s O.P X.w ↔ q.val ∈ I.refinement X.U := by
    change MulAut.conj X.w q.val ∈ C.U s ↔ _
    rw [f.one, map_one, f.radical]
    rfl
  ext l
  constructor
  · rintro ⟨q, hq, rfl⟩
    have h := (hu q).mp hq
    let x : I.P := ⟨q.val, I.refinement_le X.U h⟩
    exact a.agree x q.property ▸ (I.mem_refinement X.U x).mp h
  · intro hl
    let x := S.j l
    let m := a.dec.projection x
    let y : I.P := ⟨m, m.property.1⟩
    have hm : I.p y = l := by
      have h := a.radical (y⁻¹ * x) (a.dec.projection_inv_mul_mem x)
      rw [map_mul, map_inv, inv_mul_eq_one] at h
      exact h.trans (S.section_eq l)
    let q : O.P := ⟨m, m.property.2⟩
    exact ⟨q, (hu q).mpr ((I.mem_refinement X.U y).mpr (hm.symm ▸ hl)),
      (a.agree y q.property).symm.trans hm⟩

include a in
theorem point_levi (x : X.R) (hx : x.val ∈ C.M s) :
    X.point x = O.p (sourcePoint f.refines.le f.refines.mem x) := by
  rw [f.point, a.agree _ (f.levi hx)]
  refine congrArg O.p (Subtype.ext ?_)
  change x.val = MulAut.conj X.w⁻¹ ((C.dec s).projection ⟨x.val, f.refines.le x.property⟩).val
  rw [f.one, inv_one, map_one]
  exact (congrArg Subtype.val ((C.dec s).projection_levi ⟨x.val, hx⟩)).symm

omit f in
private theorem relative_eq {R F F' M : Subgroup H} (e : F = F')
    (hR : IsClosed (R : Set H)) (hF : IsClosed (F : Set H)) (hF' : IsClosed (F' : Set H))
    (h : M ≤ R) (k : M ≤ F) (k' : M ≤ F') :
    relativeCharacter hR hF h k = relativeCharacter hR hF' h k' := by
  subst F'
  rfl

variable [T2Space H] [SecondCountableTopology H]
include a in
theorem scalar_levi (c : StableCell C s O.P X.w) (x : X.R) (hx : x.val ∈ C.M s) :
    X.scalar x = c.ratio f.refines.le f.refines.mem x * O.χ (X.point x) := by
  have hR : IsClosed (X.R : Set H) := f.parabolic.symm ▸ c.hcP
  have hN : N ≤ X.R := (f.radical_le a).trans f.refines.radical
  have hM : C.M s ≤ X.R := f.parabolic.symm ▸ (C.dec s).levi_le
  have e : conjugateSource O.P X.w = O.P := by
    ext z
    change MulAut.conj X.w⁻¹ z ∈ O.P ↔ _
    rw [f.one, inv_one, map_one]
    rfl
  have hf : C.M s ≤ conjugateSource O.P X.w := e.symm ▸ f.levi
  let m : C.M s := ⟨x.val, hx⟩
  have hr : c.ratio f.refines.le f.refines.mem x = relativeCharacter hR O.closed hM f.levi m :=
    (f.refines.ratio_eq_relative c hR hM hf le_rfl m).trans
      (congrArg (fun δ : C.M s →* ℂˣ => δ m)
        (relative_eq e hR c.closed_conjugateSource O.closed hM hf f.levi))
  rw [hr, f.scalar, f.point]
  refine (a.convert hR f.le hN hM f.levi m).trans ?_
  rw [a.agree (Subgroup.inclusion f.le x) (f.levi hx)]
  rfl

variable [IsTopologicalGroup L]

/-- The identity cell has the point and normalization required for the
surviving term of induction from the Levi. -/
def atFace (S : I.Splitting) [CompactSpace (LeftQuotient (C.P s))]
    (hs : s.map C.action.a.toEmbedding = s) (hc : IsClosed (C.P s : Set H))
    (hp : Continuous (C.dec s).projection) (hU : IsLimitOfCompactSubgroups (C.U s))
    (hV : IsLimitOfCompactSubgroups X.U) : X.AtFace C O.p O.χ s := by
  letI : CompactSpace (LeftQuotient X.R) := f.parabolic.symm ▸ inferInstanceAs
    (CompactSpace (LeftQuotient (C.P s)))
  let c := f.refines.cell hs (O.stable_source C) O.closed hc hp 1 (by simp [f.one])
  have d : IsSemidirectDecomposition X.R (C.M s) (C.U s) := f.parabolic.symm ▸ C.dec s
  have ht : Continuous X.point := by
    rw [show X.point = I.p.comp (Subgroup.inclusion f.le) from MonoidHom.ext f.point]
    exact I.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hδ : IsPositiveSmooth X.scalar := by
    rw [show X.scalar = I.χ.comp X.point from MonoidHom.ext f.scalar]
    exact (a.positive S).comp X.point ht
  refine CellData.atFaceOfLevi f.refines c O.p O.χ d ?_ hU hV (f.image a S)
    (a.positive_opposite S) hδ ?_ (f.point_levi a) (f.scalar_levi a c)
  · exact fun x hx => ⟨1, Subgroup.one_mem _, x, hx, one_mul x⟩
  · intro x hx
    rw [f.point]
    exact (I.mem_refinement X.U _).mp (f.radical ▸ hx)
end IdentityFace

variable {C I O s} [T2Space H] [SecondCountableTopology H]
    [LocallyCompactSpace L] [NonarchimedeanGroup L]
    {ι' : Type i'} [LinearOrder ι'] (C' : IndexTwo.TerminalData D' ι')
    (t : Finset ι') {N : Subgroup H} (a : Opposed I O N)

/-- Only nested subgroup tests are needed at the longest representative. -/
def Opposed.atLongest (S : I.Splitting) [CompactSpace (LeftQuotient (C.P s))]
    (hP : I.refinement (C'.P t) = C.P s) (hU : I.refinement (C'.U t) = C.U s)
    (hM : C.M s ≤ O.P) (hs : s.map C.action.a.toEmbedding = s)
    (hc : IsClosed (C.P s : Set H)) (hp : Continuous (C.dec s).projection)
    (hu : IsLimitOfCompactSubgroups (C.U s)) (hv : IsLimitOfCompactSubgroups (C'.U t)) :
    (I.longestData C' 1 t).AtFace C O.p O.χ s :=
  IdentityFace.atFace (X := I.longestData C' 1 t)
    ⟨rfl, hP, I.refinement_le _, hM, hU.symm, fun _ => rfl, fun _ => rfl⟩ a S hs hc hp hu hv

end Langlands.Endoscopy.CoTempered.ComponentEuler.InductionChart
