import Langlands.Endoscopy.Classification.CommonMarking

/-! # Ordered transfer for a proposed packet on a fixed family of factors -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers
open HarmonicAnalysis Packet SimultaneousTransfer CoTempered CoTempered.OrderedResidual ECR.Parabolic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}

section
variable {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x)}

/-- One pair on each generating test for a proposed top packet. The factors
in the ordered datum are always those of the fixed transfer family. -/
structure GeneratorPairs (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K)
    (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x)) : Prop where
  charts : ∀ s, ∃ (Y : D.OrderedCuts x s) (A : ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s),
    Geometry Y ∧ Y.KernelRows ∧ A.Generated
  pairs : ∀ s, D.PairAt x Q s
  even : B.C.kind (B.P x).group = .evenO → ∀ s f,
    B.S.OnComponent ((B.P x).family.det s + 1) f → B.S.distribution (B.P x) Q s f = 0

namespace GeneratorPairs
open private OrderedCuts.on_span from Langlands.Endoscopy.Classification.ResidualGenerators

private def form (Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S (B.P x))
    (s : A (B.P x).I) : Distribution (B.group x).X :=
  (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ •
    ∑ j : Q.Occ, Q.pairing j ((B.P x).family.centralRelations.mkQ (s + (B.P x).sArthur)) •
      (B.group x).theta (Q.label j)

private theorem form_apply (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    form (x := x) (B := B) Q s f = B.S.distribution (B.P x) Q s f := by
  simp only [form,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul]
  rfl

variable (T : D.GeneratorPairs.{u,v,w,i,g,r,o,a,b,c,d} x Q)
include T

private theorem overlap (s : A (B.P x).I) :
    OrderedCuts.OnOverlap D x s (form (B := B) (x := x) Q s) := by
  intro f hf
  obtain ⟨t,hm,e⟩ := T.pairs s f hf
  exact ⟨t,hm,e.trans (form_apply (B := B) (Q := Q) s f).symm⟩

theorem ordered (first : ∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y) :
    D.OrderedCharacter x Q := by
  refine ⟨?_,?_,T.even⟩
  · intro s f hf
    obtain ⟨Y,A,geo,_,gen⟩ := T.charts s
    obtain ⟨n,h,e,_⟩ := OrderedCuts.on_span geo (T.overlap s) (A.generates gen hf) 1
    rw [one_smul] at e
    exact ⟨n,h,(Y.matchesSum_iff geo hf h).mpr e⟩
  intro s f hf n h hm
  obtain ⟨Y,A,geo,hk,gen⟩ := T.charts s
  have deg := ((localFactors B).2.2 D x s).1
  have hp := first (D.choice x s).pos.key (deg ▸ Nat.le_add_right _ _)
  have hn := first (D.choice x s).neg.key (deg ▸ Nat.le_add_left _ _)
  exact (hk.of_overlap geo hp hn A gen (T.overlap s) hf hm).trans (form_apply (B := B) s f)

end GeneratorPairs

theorem OrderedCharacter.ecr2 (h : D.OrderedCharacter x Q) (s : A (B.P x).I) :
    ECR.ECR2Statement Q (D.E x s) := by
  intro f hf t hm
  have hs : MatchesSum (D.E x s) f (fun _ : Fin 1 => t) := by
    rw [MatchesSum,Fin.sum_univ_one]
    exact hm
  simpa only [Fin.sum_univ_one] using h.ordered s f hf 1 _ hs

end

namespace Operators
variable {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators}
    {Q : ECR.Spectrum.PacketAt.{u,v,w,i,g,(max g r)+1,o} B.S (B.P x)}
    {F : A (B.P x).I → B.S.Test (B.P x).group → ℂ}

theorem OverlapComparisons.generators (T : R.OverlapComparisons.{u,v,w,i,g,r,o,a,b,c,d} x F)
    (eq : ∀ s f, B.S.distribution (B.P x) Q s f = F s f) :
    D.GeneratorPairs.{u,v,w,i,g,max g r,o,a,b,c,d} x Q := by
  refine ⟨T.charts,?_,fun he s f hf => (eq s f).trans ((T.even he).2.2 s f hf)⟩
  intro s f hf
  obtain ⟨t,ht,e⟩ := T.pairs s f hf
  exact ⟨t,ht,e.trans (eq s f).symm⟩

end Operators
end Langlands.Endoscopy.Classification.PacketTable.Transfers
