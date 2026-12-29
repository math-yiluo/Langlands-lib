import Langlands.Endoscopy.Classification.ProvisionalSums
import Langlands.Endoscopy.Classification.GeneratorPairs
import Langlands.Endoscopy.Classification.MixedIsolation

/-! # Discrete provisional characters with the ordered transfer choices fixed -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open HarmonicAnalysis Packet SimultaneousTransfer CoTempered CoTempered.OrderedResidual ECR.Parabolic
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1800000
universe u v w i g r o a b c d
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,r,o,a}}

/-- The all-ones vector is the only possible change of representative
for a parameter with distinct good blocks and no paired remainder. -/
theorem DistinctGood.representatives (h : B.DistinctGood x) {s t : A (B.P x).I}
    (he : (B.P x).family.centralRelations.mkQ s = (B.P x).family.centralRelations.mkQ t)
    (hne : t ≠ s) : t = s + z _ := by
  have hr : (B.P x).family.relations ≤ ⊥ := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,k,hjk,rfl⟩
    have e : j = k := h.2 hjk
    subst k
    change e j + e j = (0 : A (B.P x).I)
    funext l
    exact CharTwo.add_self_eq_zero _
  have ht : t - s ∈ (B.P x).family.centralRelations := by
    rw [← Submodule.Quotient.mk_eq_zero]
    change (B.P x).family.centralRelations.mkQ (t - s) = 0
    rw [map_sub, he, sub_self]
  rw [GoodFamily.centralRelations, le_bot_iff.mp hr, bot_sup_eq] at ht
  obtain ⟨m,hm⟩ := Submodule.mem_span_singleton.mp ht
  rcases (by decide : ∀ m : ZMod 2, m = 0 ∨ m = 1) m with rfl | rfl
  · rw [zero_smul] at hm
    exact (hne (sub_eq_zero.mp hm.symm)).elim
  · rw [one_smul] at hm
    exact (sub_eq_iff_eq_add.mp hm.symm).trans (add_comm _ _)

namespace Transfers

/-- Lift component classes, using zero for the neutral class. -/
def representative (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    (q : (B.P x).family.Full) : A (B.P x).I :=
  if q = 0 then 0 else Classical.choose ((B.P x).family.centralRelations.mkQ_surjective q)

theorem representative_eq (q : (B.P x).family.Full) :
    (B.P x).family.centralRelations.mkQ (representative B x q) = q := by
  unfold representative
  split
  · rename_i h
    rw [h, map_zero]
  · exact Classical.choose_spec ((B.P x).family.centralRelations.mkQ_surjective q)

/-- Geometric data at each ordered representative, together with the GL
comparison at zero and exchange of the two ordered factors when needed. -/
structure DiscreteSamples (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x : Key K) where
  cuts : ∀ s, D.OrderedCuts x s
  geo : ∀ s, Geometry (cuts s)
  ker : ∀ s, (cuts s).KernelRows
  span : ∀ s, ∃ A : ReferenceChart.{u,v,w,i,g,r,o,a,b,c,d} D x s, A.Generated
  opposite : B.C.kind (B.P x).group = .evenO → ∀ s f,
    B.S.OnComponent ((B.P x).family.det s + 1) f → (cuts s).sourceVector f = 0
  parity : B.C.kind (B.P x).group = .evenO → (B.P x).family.det (z _) = 0
  zeroTrace : ∀ g t, (D.L x).matching (D.L x).principal g t →
    ∀ p : (cuts 0).GLSum t.val, (D.L x).extendedTheta g = p.trace
  exchange : ∀ s, representative B x ((B.P x).family.centralRelations.mkQ s) ≠ s →
    D.Exchanges x s (s + z _)

namespace DiscreteSamples
variable (C : D.DiscreteSamples.{u,v,w,i,g,r,o,a,b,c,d} x)

/-- Undo the shift on the quotient before sampling and compensate for the
index used in `Provisional.normalized`. -/
def provisional : B.Provisional x where
  value q f := (↑(B.C.kind (B.P x).group).index : ℂ) *
    (C.cuts (representative B x (q - (B.P x).family.centralRelations.mkQ (B.P x).sArthur))).glValue f

theorem normalized (s : A (B.P x).I) (f : B.S.Test (B.P x).group) :
    C.provisional.normalized s f =
      (C.cuts (representative B x ((B.P x).family.centralRelations.mkQ s))).glValue f := by
  have hi (k : ECR.Kind) : (k.index : ℂ) ≠ 0 := by cases k <;> norm_num [ECR.Kind.index]
  simp only [Provisional.normalized, provisional, map_add, inv_mul_cancel_left₀ (hi _)]
  rw [add_sub_cancel_right]

theorem principal (g t) (h : (D.L x).matching (D.L x).principal g t) :
    (D.L x).extendedTheta g = C.provisional.normalized 0 t.val := by
  obtain ⟨A,ha⟩ := C.span 0
  have hs : B.S.Support (B.P x) 0 t.val := by
    intro _
    exact ⟨fun _ ↦ t.property, fun h ↦ (h (Submodule.zero_mem _)).elim⟩
  have hex := OrderedCuts.glSum_of_generated (C.geo 0) A ha hs
  rw [C.normalized, map_zero, show representative B x 0 = 0 by simp [representative],
    OrderedCuts.glValue, dite_eq_left hex]
  exact C.zeroTrace g t h _

theorem first (E : C.provisional.Isolation) : ECR.ECR1Statement E.packet (D.L x) :=
  fun g t h ↦ (C.principal g t h).trans (E.distribution 0 t.val).symm

variable (firsts : ∀ y : Key K, y.G.degree ≤ x.G.degree → D.ECR1 y)
include firsts

private theorem factors (s : A (B.P x).I) :
    D.ECR1 (D.choice x s).pos.key ∧ D.ECR1 (D.choice x s).neg.key := by
  have deg := ((localFactors B).2.2 D x s).1
  exact ⟨firsts _ (deg ▸ Nat.le_add_right _ _), firsts _ (deg ▸ Nat.le_add_left _ _)⟩

theorem pairs (good : B.DistinctGood x) (E : C.provisional.Isolation) (s : A (B.P x).I) :
    D.PairAt x E.packet s := by
  let t := representative B x ((B.P x).family.centralRelations.mkQ s)
  have he : (B.P x).family.centralRelations.mkQ t = (B.P x).family.centralRelations.mkQ s :=
    representative_eq (B := B) (x := x) ((B.P x).family.centralRelations.mkQ s)
  have pt : D.PairAt x E.packet t := by
    rintro f ⟨hf,k,hk,_⟩
    refine ⟨k,hk,?_⟩
    rw [E.distribution, C.normalized, he]
    obtain ⟨A,ha⟩ := C.span t
    obtain ⟨hp,hn⟩ := factors firsts t
    exact ((C.ker t).glValue_pair hp hn (C.geo t) A ha hf hk).symm
  by_cases e : t = s
  · exact e ▸ pt
  have ex : D.Exchanges x s t := by
    rw [good.representatives he.symm e]
    exact C.exchange s e
  exact ex.compare he.symm C.parity firsts (C.geo t) (C.ker t) E.packet pt

theorem vanish (he : B.C.kind (B.P x).group = .evenO) (s : A (B.P x).I)
    (f : B.S.Test (B.P x).group) (hf : B.S.OnComponent ((B.P x).family.det s + 1) f) :
    C.provisional.normalized s f = 0 := by
  let t := representative B x ((B.P x).family.centralRelations.mkQ s)
  have det : (B.P x).family.det t = (B.P x).family.det s :=
    congrArg ((B.P x).family.evenDet (C.parity he))
      (representative_eq (B := B) (x := x) ((B.P x).family.centralRelations.mkQ s))
  obtain ⟨hp,hn⟩ := factors firsts t
  rw [C.normalized]
  exact (C.ker t).glValue_zero hp hn (C.opposite he t f (by rw [det]; exact hf))

theorem generators (good : B.DistinctGood x) (E : C.provisional.Isolation) :
    D.GeneratorPairs.{u,v,w,i,g,r,o,a,b,c,d} x E.packet := by
  refine ⟨fun s ↦ ?_, C.pairs firsts good E, fun he s f hf ↦ ?_⟩
  · obtain ⟨A,ha⟩ := C.span s
    exact ⟨C.cuts s,A,C.geo s,C.ker s,ha⟩
  · exact (E.distribution s f).trans (C.vanish firsts he s f hf)

theorem ordered (good : B.DistinctGood x) (E : C.provisional.Isolation) :
    D.OrderedCharacter x E.packet := (C.generators firsts good E).ordered firsts

end DiscreteSamples
end Transfers
end Langlands.Endoscopy.Classification.PacketTable
