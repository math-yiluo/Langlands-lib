import Langlands.Endoscopy.Classification.ZeroTraceRows
import Langlands.Endoscopy.Classification.LocalAubertReference

/-! # Choice-independent GL evaluation before packet assignment -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open Packet CoTempered CoTempered.OrderedResidual
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000
universe u v w i g r o a b c d l m
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}

/-- At zero, two sums above the same test collapse to equal principal rows. -/
theorem ZeroTraceRows.congr {Y : D.OrderedCuts x 0}
    (Z : ZeroTraceRows.{u,v,w,i,g,r,o,a,l,m} Y) (hk : D.PrincipalKernel x)
    {f : B.S.Test (B.P x).group} (p q : Y.GLSum f) : p.trace = q.trace := by
  rw [← Z.collapse_character p, ← Z.collapse_character q, ← sub_eq_zero, ← map_sub]
  apply Z.ambient.kernel_iff.mp hk
  intro R
  rw [map_sub, Z.collapse_row, Z.collapse_row, sub_self]

namespace DiscreteSamples
variable (C : D.DiscreteSamples.{u,v,w,i,g,r,o,a,b,c,d} x)

/-- Restrict the test to the allowed component. The discarded part has
zero regular orbital vector. -/
theorem supported (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    ∃ k : B.S.Test (B.P x).group, B.S.Support (B.P x) s k ∧
      (C.cuts s).sourceVector f = (C.cuts s).sourceVector k := by
  by_cases he : B.C.kind (B.P x).group = .evenO
  · let d := (B.P x).family.det s
    let k : B.S.Test (B.P x).group := ⟨_,(B.splitComponentTests x).restrict f d⟩
    have hs : B.S.OnComponent d k := fun _ h => ite_eq_right h
    have hv : B.S.OnComponent (d + 1) (f - k) := by
      intro y hy
      have e := (show ∀ a b : ZMod 2, a = b ∨ a = b+1 by decide) (B.S.component _ y) d
      change f.val y - (if B.S.component _ y = d then f.val y else 0) = 0
      rw [ite_eq_left (e.resolve_right hy), sub_self]
    refine ⟨k, B.S.support_of_component hs, ?_⟩
    funext δ
    have h := congrFun (C.opposite he s (f - k) hv) δ
    simp only [OrderedCuts.sourceVector, map_sub, Pi.zero_apply] at h
    exact sub_eq_zero.mp h
  · exact ⟨f, fun h => (he h).elim, rfl⟩

theorem exists_sum (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    Nonempty ((C.cuts s).GLSum f) := by
  obtain ⟨k,hk,he⟩ := C.supported s f
  obtain ⟨A,hA⟩ := C.span s
  obtain ⟨p⟩ := OrderedCuts.glSum_of_generated (C.geo s) A hA hk
  exact ⟨{ p with vector := he.trans p.vector }⟩

/-- The component is unshifted. Evaluate the two prescribed extended GL
characters on any presentation of the regular orbital vector. -/
def Evaluates (q : (B.P x).family.Full) (f : B.S.Test (B.P x).group) (z : ℂ) : Prop :=
  ∃ p : (C.cuts (representative B x q)).GLSum f,
    z = (↑(B.C.kind (B.P x).group).index : ℂ) * p.trace

variable (Z : ZeroTraceRows.{u,v,w,i,g,r,o,a,l,m} (C.cuts 0)) (hk : D.PrincipalKernel x)
    (lower : ∀ y : Key K, y.G.degree < x.G.degree → D.ECR1 y)
include Z hk lower

theorem trace_eq (q : (B.P x).family.Full) (f : B.S.Test (B.P x).group)
    (p : (C.cuts (representative B x q)).GLSum f) :
    (C.cuts (representative B x q)).glValue f = p.trace := by
  by_cases hq : q = 0
  · subst q
    revert p
    rw [show representative B x 0 = 0 by simp [representative]]
    intro p
    rw [OrderedCuts.glValue, dite_eq_left (C.exists_sum _ _)]
    exact Z.congr hk _ p
  · let s := representative B x q
    have ne : (B.P x).family.centralRelations.mkQ s ≠ 0 := by
      rw [show (B.P x).family.centralRelations.mkQ s = q from representative_eq q]
      exact hq
    obtain ⟨hp,hn⟩ := ((localFactors B).2.2 D x s).2.1 ne
    have ep := lower _ hp
    have en := lower _ hn
    exact ((C.ker s).glValue_sum ep en ⟨p⟩ p.pair p.vector).trans (p.trace_eq ep en).symm

theorem evaluates_iff (q : (B.P x).family.Full) (f : B.S.Test (B.P x).group) (z : ℂ) :
    C.Evaluates q f z ↔ z = C.provisional.value (q + (B.P x).family.centralRelations.mkQ
      (B.P x).sArthur) f := by
  simp only [Evaluates, provisional]
  rw [add_sub_cancel_right]
  constructor
  · rintro ⟨p,h⟩
    rw [C.trace_eq Z hk lower q f p]
    exact h
  · intro h
    obtain ⟨p⟩ := C.exists_sum (representative B x q) f
    exact ⟨p, h.trans (congrArg (_ * ·) (C.trace_eq Z hk lower q f p))⟩

end DiscreteSamples
end Langlands.Endoscopy.Classification.PacketTable.Transfers
