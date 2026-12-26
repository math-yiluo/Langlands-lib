import Langlands.Endoscopy.Classification.ResidualForms
import Langlands.Endoscopy.Classification.PadicLateProof

/-! # Recovering the residual splitting from positive forms -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.Weil.Local
universe u v w i h o a l g r
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

private theorem unitary_induction {W : Type u} [Group W] [TopologicalSpace W]
    {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,u,max u h,o} K}
    {x : Key K} (T : B.GeneralLinear) (E : PadicField.{u} p)
    (hs : T.ProperSpeh.{u,v,w,i,u,max u h,o,u,h} E x)
    (q : B.ProperInduction x) (P : ParabolicModel (B.group x).X (q.Levi T))
    (hn : P.Normalized (B.group x)) (hu : B.UnitaryMembers q.residual) :
    ∀ c : q.Class, IsUnitarizable (q.ind T P c) := by
  have hg : ∀ j, (T.group (B.C.dim (q.gl j))).Unitary (T.rep (q.gl j)) :=
    fun j => (lateSpeh.{u,v,w,i,u,max u h,o,u,h} T E).1 _ (hs q j (q.gl_smaller j))
  exact T.inductionPreservesForms x q.residual q.t q.gl P hn hg hu

namespace LocalSystem
private theorem smaller_unitary {W : Type u} [Group W] [TopologicalSpace W]
    (L : LocalSystem.{u,v,w,i,g,r,o,a} W) {C : Comparisons W}
    {G : Index (Quadratic W)} (below : (L.componentClaims C).Below G)
    {K : Option (Quadratic W)} (y : Key K) (hy : y.G.Smaller G) :
    (L.table K).UnitaryMembers y := by
  obtain ⟨H,rfl,φ⟩ := y
  obtain ⟨-, -, -, -, -, -, -, -, -, hu, -⟩ := below H hy
  exact hu φ

variable (L : LocalSystem.{u,v,w,i,u,max u h,o,a} (localWeilGroup F))
    {C : Comparisons (localWeilGroup F)} {G : Index (Quadratic (localWeilGroup F))}
    (below : (L.componentClaims C).Below G) (strings : L.TowerStrings F G.extension)

include below strings in
theorem proper_ind_unitary (ψ : G.Param) :
    let B := L.table G.extension
    let T := (L.ops G.extension).linear
    let x := G.key ψ
    ∀ (q : B.ProperInduction x) (P : ParabolicModel (B.group x).X (q.Levi T)),
      P.Normalized (B.group x) → ∀ c : q.Class, IsUnitarizable (q.ind T P c) := by
  intro B T x q P hn
  have hs := L.of_towerStrings F strings
  exact unitary_induction.{u,v,w,i,h,o} (x := x) T hs.choose (hs.choose_spec x) q P hn
    (L.smaller_unitary below q.residual q.smaller)

include below strings in
theorem residualTransfer_of_formula (ψ : G.Param) :
    let R := L.ops G.extension
    let x := G.key ψ
    R.ResidualInductionFormula.{u,v,w,i,h,o,a,l} x → R.ResidualTransfer.{u,v,w,i,u,max u h,o,a,l} x := by
  intro R x hf q ht hd
  obtain ⟨hs,ha,P,A,I,J,hP,hi,hm⟩ := hf q ht hd
  have hu := L.proper_ind_unitary F below strings ψ q P hP
  exact ⟨hs,ha,P,A,I,J,hP,hi.unmarked_of_unitary hu,hm⟩

end LocalSystem

theorem residualForms : ResidualFormsStatement.{u,v,w,i,h,o,a,l} := by
  intro p hp F W L C G below strings ψ B R x
  refine ⟨L.proper_ind_unitary F below strings ψ, ?_⟩
  intro hf
  have ht := L.residualTransfer_of_formula F below strings ψ hf
  refine ⟨ht, fun rem hn => ?_⟩
  have hr := R.residualInput_of_transfer rem hn ht
  refine ⟨hr, fun hall hnt hd => ?_⟩
  have smaller : (L.claims C).SmallerPackets G := by
    intro H hH
    obtain ⟨-, -, -, -, -, -, -, hh, -⟩ := below H hH
    exact hh
  have hnorm := normalizedInductionOfSmaller L C G smaller hall ψ hnt hd hr
  obtain ⟨E,hE⟩ := L.of_towerStrings F strings
  have hpos := (lateSpeh R.linear E).2 x (hE x) hnorm
  exact ⟨hpos,L.component_unitary_of_induction below ψ hpos⟩

end Langlands.Endoscopy.Classification
