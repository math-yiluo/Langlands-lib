import Langlands.Endoscopy.CoTempered.ComponentBruhat
import Langlands.Endoscopy.CoTempered.ComponentCanonicalCell

/-! # Fixed cells obtained by refining a standard face -/

noncomputable section
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl
open Langlands.Aubert.Twisted Langlands.Endoscopy.Classification
open Langlands.Group.RelativeWeylIndexing Langlands.Aubert.General
open Induction Geometric Support Support.Saturation Classical
open Jacquet.Localization (IsLimitOfCompactSubgroups)
open scoped Pointwise
universe g g' i w

variable {L : LocalGroup.{g}}
  [LocallyCompactSpace L.identity.toSubgroup] [NonarchimedeanGroup L.identity.toSubgroup]
  {D : IndexTwo L.identity.toSubgroup}
  {ι : Type i} [LinearOrder ι] (C : IndexTwo.TerminalData D ι)
  {L' : LocalGroup.{g'}} {D' : IndexTwo L'.identity.toSubgroup}
  (O : InductionChart D D') (s t : Finset ι) (x : L.identity.toSubgroup)

local notation "H" => L.identity.toSubgroup
local notation "H'" => L'.identity.toSubgroup

/-- Tests in the original connected group for the refined removed face `t`
of `s` at `x`. The last test uses only membership in the parabolics. -/
structure RefinedFace : Prop where
  subset : s ⊆ t
  levi : C.M t ≤ C.M s
  parabolic : ∀ z ∈ C.M s, z ∈ C.P t ↔ x⁻¹ * z * x ∈ O.P
  radical : ∀ z ∈ C.M s, z ∈ C.U t → x⁻¹ * z * x ∈ O.p.ker.map O.P.subtype
  stabilizer : ∀ z ∈ C.P s, x⁻¹ * z * x ∈ O.P → z ∈ C.P t

namespace RefinedFace
variable {C O s t x} (h : RefinedFace C O s t x)
include h

theorem source : C.M t ≤ General.conjugate O.P x := by
  intro z hz
  exact (General.mem_conjugate _ _ _).mpr
    ((h.parabolic z (h.levi hz)).mp ((C.dec t).levi_le hz))

theorem refines (Y : CellData H H') (hy : Y.w = x) (hr : Y.R = C.P t) :
    CellData.Refines C s O.P Y := by
  constructor
  · rw [hr]
    exact C.anti h.subset
  · rw [hr]
    exact (C.mono h.subset).trans (C.dec t).unipotent_le
  · rw [hr, hy]
    ext z
    exact (h.parabolic z z.property).trans (General.mem_conjugate _ _ _).symm
  · rw [hr, hy]
    intro z hz
    exact h.stabilizer z z.property ((General.mem_conjugate _ _ _).mp hz)

theorem radical_subset : (C.U t : Set H) ⊆
    ((C.M s ⊓ (O.p.ker.map O.P.subtype).comap (MulAut.conj x⁻¹).toMonoidHom : Subgroup H) : Set H)
      * (C.U s : Set H) := by
  intro z hz
  let q : C.P s := ⟨z, C.anti h.subset ((C.dec t).unipotent_le hz)⟩
  let m := (C.dec s).projection q
  have hu : m.val⁻¹ * z ∈ C.U s := (C.dec s).projection_inv_mul_mem q
  have hm : m.val ∈ C.U t := by
    have he : m.val = z * (m.val⁻¹ * z)⁻¹ := by group
    rw [he]
    exact (C.U t).mul_mem hz ((C.U t).inv_mem (C.mono h.subset hu))
  exact ⟨m, ⟨m.property, (General.mem_conjugate _ _ _).mpr (h.radical m m.property hm)⟩,
    m.val⁻¹ * z, hu, mul_inv_cancel_left _ _⟩
end RefinedFace

variable [SecondCountableTopology L.identity.toSubgroup]
  (hc : ∀ u, IsClosed (C.P u : Set L.identity.toSubgroup)) [compact : ∀ u, CompactSpace (LeftQuotient (C.P u))]
  (hp : ∀ u, Continuous (C.dec u).projection) (hu : ∀ u, IsLimitOfCompactSubgroups (C.U u))
  (hχ : IsPositiveSmooth O.χ)

include hc hp hu hχ in
/-- One cell works simultaneously at all stable faces refining to `t` at `x`. -/
theorem exists_common_cell : ∃ Y : CellData H H', Y.w = x ∧
    ∀ s, s.map C.action.a.toEmbedding = s → C.action.θ x⁻¹ * x ∈ O.P →
      RefinedFace C O s t x → Nonempty (Y.AtFace C O.p O.χ s) := by
  by_cases hm : C.M t ≤ General.conjugate O.P x
  · let Y := canonicalCell O.p O.χ x (C.dec t) (hc t) (General.isClosed_conjugate _ _ O.closed) hm
    refine ⟨Y, rfl, fun s hs he h => ?_⟩
    have hr : CellData.Refines C s O.P Y := h.refines Y rfl rfl
    have hO (z : H) : C.action.θ z ∈ O.P ↔ z ∈ O.P := by rw [C.conj]; exact O.stable z
    let y : O.P := ⟨_, he⟩
    have hy : C.action.θ x⁻¹ = y.val * x⁻¹ := (mul_inv_cancel_right _ _).symm
    let c := hr.cell hs hO O.closed (hc s) (hp s) y hy
    exact ⟨canonicalCell_atFace O.p O.χ x (C.dec t) (hc t) (General.isClosed_conjugate _ _ O.closed)
      hm hr c h.levi (C.mono h.subset) h.radical_subset (hu t) O.continuous hχ⟩
  · exact ⟨⟨x, ⊥, ⊥, 1, 1⟩, rfl, fun _ _ _ h => (hm h.source).elim⟩

variable [Fintype ι] {W : Type w} [Group W] [Fintype W] {N : CoxeterMatrix ι} {cs : CoxeterSystem N W}
    {J : Finset ι} {θ : MulAut W} {r : W → L.identity.toSubgroup} {C O}
    (b : Bruhat C cs J θ O r) (diag : Diagram cs J C.action.a θ)

include b diag hc hp hu hχ in
/-- A refinement indexed just by the Weyl element and the source intersection
is enough for the repeated cells in the fixed cover. -/
theorem Bruhat.exists_cover (refineFace : W → Finset ι → Finset ι)
    (cells : ∀ s : Finset ι, s.map C.action.a.toEmbedding = s →
      ∀ w ∈ minimalReps cs J sᶜ, θ w = w → w ≠ longestRep cs J →
        RefinedFace C O s (refineFace w (simpleImage cs w sᶜ ∩ J)) (r w)) :
    ∃ X, Cover C cs J θ O X := by
  choose X hx hall using (fun w k => exists_common_cell C O (refineFace w k) (r w) hc hp hu hχ)
  refine ⟨X, b.cover diag hc X ?_⟩
  intro s hs w hw he hn
  have hy := b.equivariant w
  rw [he] at hy
  exact ⟨(hx _ _).symm, hall _ _ s hs hy (cells s hs w hw he hn)⟩

end Langlands.Endoscopy.CoTempered.ComponentEuler.FixedWeyl
