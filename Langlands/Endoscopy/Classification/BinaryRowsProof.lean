import Langlands.Endoscopy.Classification.BinaryRows
import Langlands.Endoscopy.Classification.BinaryCountsProof
import Langlands.Endoscopy.Classification.OrthogonalTestsProof
import Langlands.Endoscopy.Classification.ComponentLateProof

/-! # From isolated comparisons to tempered packets -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local Tempered BinaryTrace
open scoped Classical
universe u v w i h o a
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
set_option maxHeartbeats 1300000

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,u,max u h,o,a} (localWeilGroup F))
    {C : Comparisons (localWeilGroup F)} {row : TablePlace.{u,v,w,i,u,max u h,o,a} → Prop → Prop}
    {G : Index (Quadratic (localWeilGroup F))} {ψ : G.Param}

theorem free_of_binaryIdentity (hb : G.Binary) (ht : G.Tempered ψ)
    (ha : ((L.table G.extension).group (G.key ψ)).AbelianIndexTwo)
    (h1 : (L.transfer G.extension).ECR1 (G.key ψ)) (he : (L.table G.extension).EvenAction (G.key ψ))
    (hid : L.BinaryIdentity F G ψ) : ((L.table G.extension).packet (G.key ψ)).MultiplicityFree := by
  let B := L.table G.extension
  let x := G.key ψ
  let H := B.group x
  have hk : B.C.kind (B.P x).group = .evenO :=
    (B.kind _).trans ((congrArg Index.kind (B.group_eq x)).trans hb.1)
  refine (BinaryCounts.ofRanks B x ha hk ?_).2 he
  intro J
  obtain ⟨K,hc,hle,hK,f,hf,hθ⟩ := hid J
  refine ⟨K,hK,?_⟩
  have hs : (B.P x).sArthur = 0 := PacketTable.sArthur_eq_zero (L.presents _ x) ht
  have hsum := B.S.distribution_shift (B.packet x) 0 (H.torusTest K hc hle 1).val
  simp only [hs, zero_add, map_zero, AddChar.map_zero_eq_one, one_mul] at hsum
  rw [h1 f _ hf] at hθ
  have hr := hsum.symm.trans hθ
  change ∑ j : (B.packet x).Occ, H.theta ((B.packet x).label j) (H.torusTest K hc hle 1).val = 2 at hr
  have tr : ∑ j : (B.packet x).Occ, LinearMap.trace ℂ _ (action ha hle ((B.packet x).label j) 1) = 2 :=
    (Finset.sum_congr rfl fun j _ => (torus_trace ha hle ((B.packet x).label j) hc 1).symm).trans hr
  simp only [map_one, LinearMap.trace_one] at tr
  exact_mod_cast tr

theorem binaryIsolation_rows (hb : G.Binary) (ht : G.Tempered ψ)
    (ho : ((L.table G.extension).group (G.key ψ)).OrthogonalIdentity F G)
    (hi : L.BinaryIsolation F G ψ) :
    ComponentRows L C row G ψ ∧ L.TemperedTests G ψ ∧ (L.table G.extension).UnitaryMembers (G.key ψ) := by
  obtain ⟨Z,E,hE,hZ,hP,split,nonsplit⟩ := hi
  have h1 := (hZ.character (L.presents _ _) hE).2.1
  have main : ((L.table G.extension).packet (G.key ψ)).MultiplicityFree ∧ L.TemperedTests G ψ := by
    by_cases hs : G = binaryIndex F
    · subst G
      obtain ⟨he,D,e,hD,hr⟩ := split rfl
      exact ⟨(binaryCounts F L e ψ D hD h1 hr).2 he,(binaryRay F L e ψ).2 D hD h1 hr |>.2.2⟩
    obtain ⟨hindex,hcompact,-⟩ := (orthogonalTests F).2 L G ψ ho
    have ha := hindex.mpr hb
    refine ⟨?_,fun _ _ => binaryCharacters.{u,v,w,i,u,max u h,o,a}.2.1 _ ha (hcompact hb hs) _, fun h => (h ha).elim⟩
    rcases nonsplit hs with hc | ⟨he,hid⟩
    · exact (E.free_iff hE).mpr hc
    · exact L.free_of_binaryIdentity F hb ht ha h1 he hid
  obtain ⟨hc,hu⟩ := L.of_temperedTests ψ main.2
  exact ⟨.inr (.inr ⟨Z,E,hE,(E.free_iff hE).mp main.1,(E.component_iff hE).mp hc,hZ,hP⟩),main.2,hu⟩

variable {N : ℕ} (s : L.PadicRows F C row N)

include s in
theorem PadicRows.componentRows (hG : G.degree = N) : ComponentEarlyRows L C row G := by
  refine ⟨fun H eq => s.restricted H (eq.trans hG),?_⟩
  intro H eq below res φ ht
  obtain ⟨ho,bin,other⟩ := s.rows H (eq.trans hG) below res φ ht
  by_cases hb : H.Binary
  · exact (L.binaryIsolation_rows F (C := C) (row := row) hb ht ho (bin hb)).1
  · exact other hb

include s in
theorem PadicRows.tests (rules : RowPrinciples row) (hG : G.degree = N)
    (below : (L.componentClaims C).Below G) (ht : G.Tempered ψ) :
    L.TemperedTests G ψ ∧ (L.table G.extension).UnitaryMembers (G.key ψ) := by
  have res := s.restricted G hG below
  obtain ⟨ho,bin,other⟩ := s.rows G hG below res ψ ht
  by_cases hb : G.Binary
  · exact (L.binaryIsolation_rows F (C := C) (row := row) hb ht ho (bin hb)).2
  have hn := mt ((orthogonalTests F).2 L G ψ ho).1.mp hb
  have hc := ((other hb).stage rules below res ht).2.2.1
  have hm := ((L.table G.extension).componentMembers_iff_of_not_abelianIndexTwo _ hn).mp hc
  have ht' : L.TemperedTests G ψ := ⟨fun ha => (hn ha).elim, fun _ => hm⟩
  exact ⟨ht',(L.of_temperedTests ψ ht').2⟩

end LocalSystem

theorem binaryRows : BinaryRowsStatement.{u,v,w,i,h,o,a} := by
  intro p _ F W L C row
  refine ⟨fun G hb ψ ht => L.binaryIsolation_rows F hb ht,?_⟩
  intro N s G hG
  have data := s.componentRows F L hG
  exact ⟨data,fun rules => ⟨data.early rules,fun below _ ht => s.tests F L rules hG below ht⟩⟩

end Langlands.Endoscopy.Classification
