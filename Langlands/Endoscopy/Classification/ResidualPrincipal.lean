import Langlands.Endoscopy.Classification.CompositionRow
import Langlands.Endoscopy.Classification.LocalAubertOverlap
import Langlands.Endoscopy.Classification.LocalAubertTranspose

/-! # Principal tests for parabolic contraction of an ordered pair -/

noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable
open Packet HarmonicAnalysis ECR.Parabolic
open scoped Classical
universe u v w i g r o a l
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}
    (D : B.Transfers.{u,v,w,i,g,r,o,a})

namespace Transfers

/-- Present a principal datum at a parameter equal to the table entry. The
coset, embedding and extension operator are unchanged. -/
abbrev stableAt (z : Key K) {Q : ECR.Parameter.{u,v,w,i} B.C} (e : B.P z = Q)
    (h : D.ECR1 z) : Stable.{u,v,w,i,g,max g (r+1),a,g,o}
      (S := B.S) (P := Q) (e ▸ B.packet z) where
  datum := {
    Coset := (D.L z).Coset
    test := (D.L z).test
    extendedTheta := (D.L z).extendedTheta
    Embedding := (D.L z).Embedding
    principal := (D.L z).principal
    matching := fun ξ b t => (D.L z).matching ξ b
      ((show Q.group = (B.P z).group from congrArg ECR.Parameter.group e.symm) ▸ t) }
  ecr := by subst Q; exact h

section Coordinates
variable {Q : ECR.Parameter.{u,v,w,i} B.C} {L : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S Q}
    (A : Stable.{u,v,w,i,g,max g (r+1),a,g,o} L) [Small.{a} A.datum.Coset]

/-- The ordered factor interface places principal cosets in the embedding
universe. Reindex the coset and keep only the distinguished embedding. -/
def rechart : Stable.{u,v,w,i,g,max g (r+1),g,a,o} L where
  datum := {
    Coset := Shrink.{a} A.datum.Coset
    test := fun f => A.datum.test (f ∘ equivShrink.{a} A.datum.Coset)
    extendedTheta := fun f => A.datum.extendedTheta ⟨_, f.property⟩
    Embedding := PUnit.{g+1}
    principal := PUnit.unit
    matching := fun _ f => A.datum.matching A.datum.principal ⟨_, f.property⟩ }
  ecr := fun f => A.ecr ⟨_, f.property⟩

theorem rechart_test (b : A.Test) (t : B.S.ConnectedTest Q.group) (hb : A.Matches b t) :
    ∃ c : (rechart A).Test, (rechart A).Matches c t ∧
      (rechart A).datum.extendedTheta c = A.datum.extendedTheta b := by
  let e := equivShrink.{a} A.datum.Coset
  have eq : (b.val ∘ e.symm) ∘ e = b.val := funext fun z => congrArg b.val (e.symm_apply_apply z)
  have ok : A.datum.test ((b.val ∘ e.symm) ∘ e) := eq.symm ▸ b.property
  have aux : (⟨_, ok⟩ : A.Test) = b := Subtype.ext eq
  refine ⟨⟨b.val ∘ e.symm, ok⟩, ?_⟩
  change A.Matches ⟨_,ok⟩ t ∧ A.datum.extendedTheta ⟨_,ok⟩ = _
  rw [aux]
  exact ⟨hb,rfl⟩

end Coordinates

end Transfers

namespace Side
variable {M N : Multiset B.C.Block} (p : B.Side x M) (q : B.Side y N)

/-- Use the test at a common key as a test at the specified factor. -/
def fromKey {z : Key K} (e : q.key = z) (t : B.S.ConnectedTest (B.P z).group) :
    B.S.ConnectedTest q.factor.param.group :=
  (congrArg ECR.Parameter.group ((congrArg B.P e.symm).trans q.eq)) ▸ t

theorem atKey_fromKey {z : Key K} (e : q.key = z) (t : B.S.ConnectedTest (B.P z).group) :
    q.atKey e (q.fromKey e t) = t := by
  have aux {G H : B.C.G} (h : G = H) (t : B.S.ConnectedTest G) :
      (h.symm ▸ (h ▸ t : B.S.ConnectedTest H) : B.S.ConnectedTest G) = t := by
    subst H; rfl
  exact aux (congrArg ECR.Parameter.group ((congrArg B.P e.symm).trans q.eq)) t

theorem common_match (e : q.key = p.key) (hp : D.ECR1 p.key) (hq : D.ECR1 q.key)
    (t : B.S.ConnectedTest p.factor.param.group) (ht : p.PrincipalImage D t) :
    let A := D.stableAt p.key p.eq hp
    let A₀ := D.stableAt q.key q.eq hq
    ∃ (b : A.Test) (c : A₀.Test), A.Matches b t ∧
      A₀.Matches c (q.fromKey e (p.atKey rfl t)) ∧
      A.datum.extendedTheta b = A₀.datum.extendedTheta c := by
  obtain ⟨b,hb⟩ := ht
  have aux {z : Key K} (d : q.key = z) (u : B.S.ConnectedTest (B.P z).group)
      (b : SchwartzBruhat (D.gl z).glGroup.X) (h : (D.L z).matching (D.L z).principal b u) :
      ∃ c : SchwartzBruhat (D.gl q.key).glGroup.X,
        (D.L q.key).matching (D.L q.key).principal c (q.atKey rfl (q.fromKey d u)) ∧
        (D.L z).extendedTheta b = (D.L q.key).extendedTheta c := by
    subst z
    exact ⟨b, by rw [q.atKey_fromKey]; exact h, rfl⟩
  obtain ⟨c,hc,eq⟩ := aux e (p.atKey rfl t) b hb
  exact ⟨b,c,hb,hc,eq⟩

end Side

namespace Transfers
variable {b : Multiset B.C.Block} (T : GeneralLinearData.{u,v,w,l} B.C b)
    {s : A (B.P x).I} {t : A (B.P y).I}

/-- Two ordered choices differing by induction on the positive side only.
The first key is the larger one. -/
structure PrincipalFactors (x y : Key K) (s : A (B.P x).I) (t : A (B.P y).I) where
  posEta : (D.choice x s).pos.factor.eta = (D.choice y t).pos.factor.eta
  negEta : (D.choice x s).neg.factor.eta = (D.choice y t).neg.factor.eta
  posIndex : B.C.kind (D.choice y t).pos.factor.param.group = .evenO →
    B.C.kind (D.choice x s).pos.factor.param.group = .evenO
  same : (D.choice y t).neg.key = (D.choice x s).neg.key
  pos : D.ECR1 (D.choice x s).pos.key
  pos₀ : D.ECR1 (D.choice y t).pos.key
  neg : D.ECR1 (D.choice x s).neg.key
  ct : B.S.ConnectedTest (D.choice x s).pos.factor.param.group →
    Expansion T (B.S.ConnectedTest (D.choice y t).pos.factor.param.group)

namespace PrincipalFactors
variable {D T} (F : D.PrincipalFactors T x y s t)

include F in
theorem neg₀ : D.ECR1 (D.choice y t).neg.key := F.same.symm ▸ F.neg

variable [∀ z, Small.{a} (D.L z).Coset]

def factors : Factors.{u,v,w,i,g,max g (r+1),o,a,g,l} T (D.E y t) (D.E x s) where
  posEta := F.posEta
  negEta := F.negEta
  posIndex := F.posIndex
  negKind := congrArg (fun z => B.C.kind z.group)
    ((D.choice x s).neg.eq.symm.trans ((congrArg B.P F.same.symm).trans (D.choice y t).neg.eq))
  pos := rechart (D.stableAt _ (D.choice x s).pos.eq F.pos)
  pos₀ := rechart (D.stableAt _ (D.choice y t).pos.eq F.pos₀)
  neg := rechart (D.stableAt _ (D.choice x s).neg.eq F.neg)
  neg₀ := rechart (D.stableAt _ (D.choice y t).neg.eq F.neg₀)
  ct := F.ct
  linear := B.Y.testLinearity _

abbrev index (D : B.Transfers.{u,v,w,i,g,r,o,a}) (x y : Key K)
    (s : A (B.P x).I) (t : A (B.P y).I) :=
  sheets (B.C.kind (D.choice x s).pos.factor.param.group)
    (B.C.kind (D.choice y t).pos.factor.param.group)

abbrev weight (D : B.Transfers.{u,v,w,i,g,r,o,a}) (T : GeneralLinearData.{u,v,w,l} B.C b)
    (x : Key K) (s : A (B.P x).I) :=
  T.twisted (D.choice x s).pos.factor.eta (D.choice x s).pos.factor.isCharacter

/-- Contract the positive constant term and carry the other test through the
common key. The normalization includes the possible change of component index. -/
def send (h : (D.E x s).Tests) : (D.E y t).Tests := by
  let U := F.ct h.1
  let v : SchwartzBruhat (B.Y.group (D.choice y t).pos.factor.param.group).X :=
    (↑(index D x y s t) : ℂ)⁻¹ • ∑ j, weight D T x s (U.gl j) •
      (show SchwartzBruhat _ from (U.rest j).val)
  refine ⟨⟨v,?_⟩, (D.choice y t).neg.fromKey F.same ((D.choice x s).neg.atKey rfl h.2)⟩
  intro z hz
  change (B.Y.group (D.choice y t).pos.factor.param.group).X at z
  change v z = 0
  simp only [v, Submodule.coe_smul_of_tower, Pi.smul_apply, Submodule.coe_sum, Finset.sum_apply,
    smul_eq_mul, (show ∀ j, (U.rest j).val.val z = 0 from fun j => (U.rest j).property z hz),
    mul_zero, Finset.sum_const_zero]

omit [∀ z, Small.{a} (D.L z).Coset] in
theorem send_pos (h : (D.E x s).Tests) :
    (F.send h).1.val.val = (F.ct h.1).average T (index D x y s t) (weight D T x s)
      (fun u => u.val.val) := by
  funext z
  change (B.Y.group (D.choice y t).pos.factor.param.group).X at z
  simp only [send, Expansion.average, Submodule.coe_smul_of_tower, Pi.smul_apply,
    Submodule.coe_sum, Finset.sum_apply, smul_eq_mul]

/-- The remaining test comparison on the positive side in the principal
cosets of the actual table. -/
def PositiveTrace : Prop :=
  ∀ h, let U := F.ct h
       let p := (D.choice x s).pos
       let q := (D.choice y t).pos
       ∃ (b : SchwartzBruhat (D.gl p.key).glGroup.X)
         (c : Fin U.n → SchwartzBruhat (D.gl q.key).glGroup.X),
       (D.L p.key).matching (D.L p.key).principal b (p.atKey rfl h) ∧
       (∀ j, (D.L q.key).matching (D.L q.key).principal (c j) (q.atKey rfl (U.rest j))) ∧
       (index D x y s t : ℂ) * (D.L p.key).extendedTheta b =
         ∑ j, weight D T x s (U.gl j) * (D.L q.key).extendedTheta (c j)

theorem linked (hp : F.PositiveTrace) (h : (D.E x s).Tests)
    (hn : (D.choice x s).neg.PrincipalImage D h.2) : F.factors.Linked h (F.send h) := by
  obtain ⟨b,c,hb,hc,ht⟩ := hp h.1
  obtain ⟨b',hb',eb⟩ := rechart_test (D.stableAt _ (D.choice x s).pos.eq F.pos) b h.1 hb
  choose c' hc' ec using fun j => rechart_test (D.stableAt _ (D.choice y t).pos.eq F.pos₀)
    (c j) ((F.ct h.1).rest j) (hc j)
  obtain ⟨u,v,hu,hv,eu⟩ := Side.common_match D _ _ F.same F.neg F.neg₀ h.2 hn
  obtain ⟨u',hu',eu'⟩ := rechart_test _ u _ hu
  obtain ⟨v',hv',ev'⟩ := rechart_test _ v _ hv
  refine ⟨F.send_pos h, ⟨b',c',hb',hc',?_⟩, ⟨u',v',hu',hv',eu'.trans (eu.trans ev'.symm)⟩⟩
  exact (congrArg (fun z => (index D x y s t : ℂ) * z) eb).trans (ht.trans
    (Finset.sum_congr rfl fun j _ => congrArg (fun z => weight D T x s ((F.ct h.1).gl j) * z)
      (ec j).symm))

end PrincipalFactors
end Transfers
end Langlands.Endoscopy.Classification.PacketTable
