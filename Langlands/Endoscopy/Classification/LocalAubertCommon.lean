import Langlands.Endoscopy.Classification.LocalPrincipalData
import Langlands.Endoscopy.Classification.LeviExpansion

/-! # Connected parabolic terms in the two Aubert comparisons -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open HarmonicAnalysis PrincipalCuts BaseChange
open scoped Classical
universe u v w i g r o a b d

namespace LocalGroup.Cuts
variable {L : LocalGroup.{g}} {I : Type} {H : OpenSubgroup L.X}
    (C : Cuts.{g,r} L H I)

/-- Compare parabolic subgroups after identifying the acting group with the
distinguished open subgroup. -/
def SameParabolic (h : H = L.identity) (j : I) (P : Ordinary.{g,r} L) : Prop :=
  let D : Cut L L.identity := h ▸ C.cut j
  D.P = P.P ∧ D.M = P.M ∧ D.U = P.U

theorem inducedTrace_eq_term (h : H = L.identity) (j : I) (P : Ordinary.{g,r} L)
    (e : C.SameParabolic h j P) (π : L.Irr.{g,r}) (f : SchwartzBruhat L.X) :
    (C.cut j).inducedTrace ((C.cut j).jacquet π) (C.induced j π) f =
      P.term π (restrict L f) := by
  subst H
  have aux (D : Cut L L.identity)
      (ha : IsAdmissible (D.induce (D.jacquet π)).representation)
      (hP : D.P = P.P) (hM : D.M = P.M) (hU : D.U = P.U) :
      D.inducedTrace (D.jacquet π) ha f = P.term π (restrict L f) := by
    cases P
    cases D
    dsimp only at hP hM hU
    subst_vars
    rfl
  exact aux (C.cut j) (C.induced j π) e.1 e.2.1 e.2.2

theorem alternating_eq_terms [Fintype I] (h : H = L.identity)
    {Q : Type u} (G : Index Q) (P : Label G → Ordinary.{g,r} L)
    (e : I ≃ ↥(standard G))
    (hr : ∀ j, C.rank j = splitRank G (e j).val)
    (he : ∀ j, C.SameParabolic h j (P (e j).val))
    (π : L.Irr.{g,r}) (f : SchwartzBruhat L.X) :
    C.alternating π f =
      ∑ q ∈ standard G, (-1 : ℂ) ^ splitRank G q * (P q).term π (restrict L f) := by
  simp only [alternating, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [← Finset.sum_attach (standard G), ← Finset.univ_eq_attach, ← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hr j, C.inducedTrace_eq_term h j _ (he j)]

end LocalGroup.Cuts

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} {Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H}

theorem acting_zero (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K) :
    B.acting x 0 = (B.group x).identity :=
  ite_eq_right fun h => h.2 (B.P x).family.plus.zero_mem

/-- A single component calculation gives the connected normalization on
the principal side as soon as the two lists of parabolics agree. -/
theorem GLComparison.PrincipalData.normalized_of_induction (A : Y.PrincipalData)
    (M : B.Models) {J : B.Duality} (hJ : J = B.duality M) {I : Type} [Fintype I]
    (C : LocalGroup.Cuts.{g,r} (B.group x) (B.acting x 0) I) (hi : M.Induction x 0 C)
    (e : I ≃ ↥(standard x.G)) (hr : ∀ j, C.rank j = splitRank x.G (e j).val)
    (he : ∀ j, C.SameParabolic (B.acting_zero x) j (A.ordinary (e j).val)) :
    A.Normalized J := by
  subst J
  intro π t
  have ht : B.S.Support (B.P x) 0 t.val :=
    fun _ => ⟨fun _ => t.property, fun hn => (hn (B.P x).family.plus.zero_mem).elim⟩
  exact (hi π t.val ht).trans
    (C.alternating_eq_terms (B.acting_zero x) x.G A.ordinary e hr he π t.val)

end PacketTable
end Langlands.Endoscopy.Classification
