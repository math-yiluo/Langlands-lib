import Langlands.Endoscopy.CoTempered.ComponentFixedCells
import Langlands.Representation.Geometric.OrbitRepresentatives
import Langlands.Representation.Geometric.ClosedSubgroupOrbitOrdering

/-! # From a Bruhat bijection to the fixed Weyl cover -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl
open Langlands.Aubert.Twisted Langlands.Endoscopy.Classification
open Langlands.Group.RelativeWeylIndexing Langlands.Aubert.General
open Induction Geometric Support Support.Saturation Classical
universe g g' i w

section Transport
variable {G : Type g} [Group G] {H : Type g'} [Group H] (f : G ≃* H)
  (P Q : Subgroup G) (P' Q' : Subgroup H) (m : G)
  (hp : ∀ x, x ∈ P ↔ f (m * x * m⁻¹) ∈ P') (hq : ∀ x, x ∈ Q ↔ f x ∈ Q')

include hp hq in
private theorem translate_iff (x y : G) :
    DoubleCoset.mk P' Q' (f (m * x)) = DoubleCoset.mk P' Q' (f (m * y)) ↔
      DoubleCoset.mk P Q x = DoubleCoset.mk P Q y := by
  constructor
  · intro h
    obtain ⟨p, h₁, q, h₂, h₃⟩ := DoubleCoset.eq.mp h
    have h₄ : m⁻¹ * f.symm p * m ∈ P := by
      rw [hp, show m * (m⁻¹ * f.symm p * m) * m⁻¹ = f.symm p by group, f.apply_symm_apply]
      exact h₁
    have h₅ : f.symm q ∈ Q := by rwa [hq, f.apply_symm_apply]
    refine DoubleCoset.eq.mpr ⟨_, h₄, _, h₅, ?_⟩
    have h₆ := congrArg f.symm h₃
    simp only [map_mul, f.symm_apply_apply] at h₆
    simpa only [mul_assoc, inv_mul_cancel_left] using congrArg (m⁻¹ * ·) h₆
  · intro h
    obtain ⟨p, h₁, q, h₂, rfl⟩ := DoubleCoset.eq.mp h
    refine DoubleCoset.eq.mpr ⟨_, (hp p).mp h₁, _, (hq q).mp h₂, ?_⟩
    simp only [← map_mul]
    congr 1
    group

include hp hq in
/-- Change the group by an isomorphism and the inducing parabolic by a
conjugation. The orbit convention uses inverses of representatives. -/
theorem translated_bijective {α : Type*} (r : α → G)
    (bij : Function.Bijective (fun a => DoubleCoset.mk P Q (r a)⁻¹)) :
    Function.Bijective (fun a => DoubleCoset.mk P' Q' (f (r a * m⁻¹))⁻¹) := by
  have h (a : α) : (f (r a * m⁻¹))⁻¹ = f (m * (r a)⁻¹) := by
    rw [← map_inv, mul_inv_rev, inv_inv]
  constructor
  · intro a b hab
    dsimp only at hab
    rw [h, h, translate_iff f P Q P' Q' m hp hq] at hab
    exact bij.1 hab
  · intro z
    induction z using Quotient.inductionOn with
    | h z =>
      obtain ⟨a, ha⟩ := bij.2 (DoubleCoset.mk P Q (m⁻¹ * f.symm z))
      have eq := (translate_iff f P Q P' Q' m hp hq _ _).mpr ha
      rw [mul_inv_cancel_left, f.apply_symm_apply] at eq
      exact ⟨a, (congrArg (DoubleCoset.mk P' Q') (h a)).trans eq⟩
end Transport

variable {L : LocalGroup.{g}}
  [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
  {D : IndexTwo L.identity.toSubgroup}
  {ι : Type i} [Fintype ι] [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  {L' : LocalGroup.{g'}} {D' : IndexTwo L'.identity.toSubgroup}
  {W : Type w} [Group W] [Fintype W] {N : CoxeterMatrix ι} (cs : CoxeterSystem N W)
  (J : Finset ι) (θ : MulAut W) (O : InductionChart D D')
  (r : W → L.identity.toSubgroup)

/-- Bruhat representatives for the opposite source. Their inverses give
the double cosets, equivariantly up to multiplication by the source. -/
structure Bruhat : Prop where
  one : r (longestRep cs J) = 1
  equivariant : ∀ w, C.action.θ (r w)⁻¹ * r (θ w) ∈ O.P
  bijective : ∀ s : Finset ι, Function.Bijective (fun w : ↥(minimalReps cs J sᶜ) =>
    DoubleCoset.mk O.P (C.P s) (r w.val)⁻¹)

variable {C cs J θ O r} (h : Bruhat C cs J θ O r) (diag : Diagram cs J C.action.a θ)
  {s : Finset ι} (hs : s.map C.action.a.toEmbedding = s)

include h diag hs in
theorem Bruhat.fixed_iff (w : ↥(minimalReps cs J sᶜ)) :
    DoubleCoset.mk O.P (C.P s) (r w.val)⁻¹ =
      DoubleCoset.mk O.P (C.P s) (C.action.θ (r w.val)⁻¹) ↔ θ w.val = w.val := by
  have hc : sᶜ.map C.action.a.toEmbedding = sᶜ := by
    rw [stable_iff C.square]
    intro i
    rw [Finset.mem_compl, Finset.mem_compl, (stable_iff C.square s).mp hs]
  let u : ↥(minimalReps cs J sᶜ) := ⟨θ w.val, (mem_minimalReps _ _ _ _).mpr
    (diag.minimal hc ((mem_minimalReps _ _ _ _).mp w.property))⟩
  have eq : DoubleCoset.mk O.P (C.P s) (r u.val)⁻¹ =
      DoubleCoset.mk O.P (C.P s) (C.action.θ (r w.val)⁻¹) := by
    refine DoubleCoset.eq.mpr ⟨_, h.equivariant w.val, 1, (C.P s).one_mem, ?_⟩
    dsimp only [u]
    group
  rw [← eq]
  exact ⟨fun hm => congrArg Subtype.val ((h.bijective s).1 hm).symm,
    fun he => by rw [show u = w from Subtype.ext he]⟩

variable [SigmaCompactSpace L.identity.toSubgroup]
  (hc : ∀ s, IsClosed (C.P s : Set L.identity.toSubgroup))
  (X : W → Finset ι → CellData L.identity.toSubgroup L'.identity.toSubgroup)

include h diag hc in
/-- Ordering and identification of the fixed cells follow from the
Bruhat bijection. Only the nonlongest fixed cells require local data. -/
theorem Bruhat.cover
    (cells : ∀ s : Finset ι, s.map C.action.a.toEmbedding = s →
      ∀ w ∈ minimalReps cs J sᶜ, θ w = w → w ≠ longestRep cs J →
        let x := X w (simpleImage cs w sᶜ ∩ J)
        r w = x.w ∧ Nonempty (x.AtFace C O.p O.χ s)) :
    Cover C cs J θ O X := by
  intro s hs
  obtain ⟨n, ⟨z⟩⟩ := closedSubgroupOrbitOrdering L.identity.toSubgroup O.P (C.P s) O.closed
    (hc s) (Finite.of_surjective _ (h.bijective s).2)
  obtain ⟨e, d, hr⟩ := z.classifiedRepresentatives (fun w : ↥(minimalReps cs J sᶜ) => r w.val)
    (h.bijective s)
  let i : ↥(representatives cs J θ s) ↪ ↥(minimalReps cs J sᶜ) :=
    ⟨fun w => ⟨w.val, (Finset.mem_filter.mp w.property).1⟩,
      fun _ _ he => Subtype.ext (congrArg (fun v : ↥(minimalReps cs J sᶜ) => v.val) he)⟩
  let c := i.trans e.symm.toEmbedding
  have ec (a : ↥(representatives cs J θ s)) : e (c a) = i a := e.apply_symm_apply _
  refine ⟨n, d, c, ?_, ?_⟩
  · intro j
    rw [IsFixed, quotientMap_mem_cosetOrbit_iff, hr, h.fixed_iff diag hs]
    constructor
    · intro hj
      refine ⟨⟨(e j).val, Finset.mem_filter.mpr ⟨(e j).property, hj⟩⟩, e.injective ?_⟩
      rw [ec]
      rfl
    · rintro ⟨a, rfl⟩
      rw [ec]
      exact (Finset.mem_filter.mp a.property).2
  · intro a
    rw [hr, ec]
    change (a.val = longestRep cs J → r a.val = 1) ∧ _
    obtain ⟨hm, hf⟩ := Finset.mem_filter.mp a.property
    exact ⟨fun he => he.symm ▸ h.one, cells s hs a.val hm hf⟩

end Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl
