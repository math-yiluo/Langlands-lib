import Langlands.Endoscopy.Classification.LocalPlaneAlignment
import Langlands.Endoscopy.Classification.LocalPlaneWhittaker
import Langlands.Endoscopy.Classification.LocalAubertInput
import Langlands.Endoscopy.Classification.LocalAubertTransfer

/-! # The ordinary Arthur plane by commutation with transfer -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet Index PacketTable.AubertFamily Langlands.Weil.Local HarmonicAnalysis
open scoped Classical PadicField.CanonicalLocalField
universe u v w i g r o a l

namespace PacketTable
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K} {M : B.Models}
    {R : InfinitesimalData.{u,v,w,l} B.C} {X : B.AubertRow R x} {d : ℕ}

theorem AubertRow.PlaneComparison.distribution (A : X.PlaneComparison M d)
    (h : B.PlaneBlock (B.P x) d) {J : B.Duality} (hJ : J = B.duality M)
    (s : Packet.A (B.P x).I) (f : B.S.Test (B.P x).group) (hf : B.S.Support (B.P x) s f) :
    B.S.distribution (B.P x) (B.packet x) s f = (-1 : ℂ) ^ (d / 2) * X.sum J s f := by
  subst J
  have hv := virtual_of_computes M X A.computes
  simp only [ECR.Spectrum.distribution, AubertRow.sum, h.mkQ, AddChar.map_zero_eq_one, one_mul]
  rw [mul_left_comm]
  congr 1
  rw [← A.occurrences.sum_comp, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [A.labels, hv _ _ _ hf]
  change _ = (-1 : ℂ) ^ (d / 2) *
    ((-1 : ℂ) ^ (M (B.P x).group).rank (X.swap.old.label j) * _)
  rw [neg_one_pow_eq_pow_mod_two ((M (B.P x).group).rank (X.swap.old.label j)), A.parity,
    ← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]
  rfl

namespace AubertFamily
variable {U : B.AubertFamily.{u,v,w,i,g,r,o,l} 2} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {b : x.G.degree ≤ 2} {c : x.G.CoTempered x.ψ} {cl : Closed (n := 2) D x}

private theorem plane_side {y : Key K} (hy : y.G.degree ≤ 2 ∧ y.G.CoTempered y.ψ)
    {P : ECR.Parameter.{u,v,w,i} B.C} (e : B.P y = P)
    (A : (U.source y hy.1 hy.2).PlaneComparison M d)
    (hd : B.PlaneBlock P d) (hJ : U.J = B.duality M) (t : B.S.ConnectedTest P.group) :
    B.S.connectedValue P (e ▸ B.packet y) t = (-1 : ℂ) ^ (d / 2) *
      (U.source y hy.1 hy.2).sum U.J 0
        ((show P.group = (B.P y).group from congrArg ECR.Parameter.group e.symm) ▸ t.val) := by
  subst P
  exact A.distribution hd hJ 0 t.val fun _ =>
    ⟨fun _ => t.property, fun hn => (hn (B.P y).family.plus.zero_mem).elim⟩

theorem PlaneRows.relations (A : U.PlaneRows D x b c cl M)
    (h : B.PlaneBlock (B.P x) 2)
    (hp : ∀ s, B.PlaneBlock (D.choice x s).pos.factor.param (if s = 0 then 2 else 0))
    (hm : ∀ s, B.PlaneBlock (D.choice x s).neg.factor.param (if s = 0 then 0 else 2))
    {T : Twisted D x} (hn : ∀ f, (D.L x).extendedTheta f = -T f)
    (hp' : U.Principal D x b c T) (he : U.Endoscopic D x b c cl) :
    D.ECR1 x ∧ D.ECR2 x := by
  constructor
  · intro f t ht
    have hs : B.S.Support (B.P x) 0 t.val := fun _ =>
      ⟨fun _ => t.property, fun h0 => (h0 (B.P x).family.plus.zero_mem).elim⟩
    rw [hn, hp' f t ht, ECR.Spectrum.connectedValue, A.main.distribution h A.duality 0 _ hs,
      show 2 / 2 = (1 : ℕ) by decide, pow_one, neg_one_mul]
  · intro s f hf t ht
    let z := D.choice x s
    have p := plane_side (U := U) (cl s).1 z.pos.eq (A.pos s) (hp s) A.duality t.1
    have m := plane_side (U := U) (cl s).2 z.neg.eq (A.neg s) (hm s) A.duality t.2
    have sides : (D.E x s).value t =
        ((-1 : ℂ) ^ ((if s = 0 then 2 else 0) / 2 : ℕ) * U.sideSum z.pos (cl s).1 t.1) *
        ((-1 : ℂ) ^ ((if s = 0 then 0 else 2) / 2 : ℕ) * U.sideSum z.neg (cl s).2 t.2) :=
      congrArg₂ (· * ·) p m
    rw [sides, A.main.distribution h A.duality s _ hf, he s f hf t ht, mul_mul_mul_comm]
    by_cases hs : s = 0 <;> simp [hs, z]

end AubertFamily
end PacketTable

namespace PadicPlane
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    (L : LocalSystem.{u,v,w,i,g,max (u+1) r,o,a} (localWeilGroup F))
    (M : (L.table none).OrdinaryCatalog) (P : Data F M)

/-- Comparison of matching tests and commutation with the two Aubert
operators, on the keys of the ordinary plane in row normalization. -/
def Transfer (ho : L.OrdinaryPlane M) :
    let x := (oddSO 1).key (plane (localWeilGroup F) true)
    let D := L.row.transfer none
    let U := family P
    let c : x.G.CoTempered x.ψ := arthur_coTempered _
    let X := U.source x le_rfl c
    Charts F D X.swap → Prop := by
  intro x D U c X Q
  let Z := Q.comparison (show 0 < 2 by decide)
  let cl := ordinary_closed L.row M
  exact Z.transport.SameHaar ∧ Z.SameMatching ∧
    D.PrincipalAubert x U.J Z.transport.inputTrace Z.cuts ∧
    (∀ s, D.EndoscopicAubert x U.J s) ∧
    ∃ ht : X.swap.PlaneTwists D,
      ∀ s, U.EndoscopicKeys D x le_rfl c cl s (L.row.planeAlignment M U ho c cl ht s)

set_option maxHeartbeats 2000000 in
theorem transfer_application
    (endpoint : ∀ H, (L.table none).index H = splitEven 0 →
      Nonempty (((L.table none).Y.group H).X ≃* (Fin 0 → F.Carrier) ≃ₗ[F.Carrier] (Fin 0 → F.Carrier)))
    (C : Comparisons (localWeilGroup F)) (hb : (L.row.claims C).Below (oddSO 1))
    (hearly : L.row.Early C (oddSO 1)) (ho : L.OrdinaryPlane M) (he : Endpoint P.operators) :
    let x : Key (W := localWeilGroup F) none := (oddSO 1).key (plane _ true)
    let D := L.row.transfer none
    let U := family P
    let c : x.G.CoTempered x.ψ := arthur_coTempered _
    let X := U.source x le_rfl c
    ∀ (Q : Charts F D X.swap) (ψ : UnitaryAdditiveCharacter F.Carrier),
      Q.WhittakerQuotient ψ → InducedPacket P.operators X → Transfer L M P ho Q →
      L.row.Character x.G x.ψ ∧ L.PointCharacter x.G x.ψ ∧
      L.ArthurTrace ∧ ((L.table none).packet x).MultiplicityFree ∧
      X.Prescribed U.J ∧ ∀ f, (D.L x).extendedTheta f =
        -(Q.comparison (show 0 < 2 by decide)).cuts f := by
  intro x D U c X Q ψ W A ht
  let Z := Q.comparison (show 0 < 2 by decide)
  let cl := ordinary_closed L.row M
  let B := L.table none
  have h0 : B.TrivialEndpoint := by
    intro H hH
    obtain ⟨α⟩ := endpoint H hH
    exact ⟨fun x y => α.injective (LinearEquiv.ext fun _ => Subsingleton.elim _ _)⟩
  have whole (y : Key (W := localWeilGroup F) none) (b : y.G.degree ≤ 2)
      (cy : y.G.CoTempered y.ψ) (hy : y = x) :
      (U.source y b cy).PlaneComparison P.operators.models 2 := by
    subst y
    exact A.realization.comparison le_rfl
  have rows : U.PlaneRows D x le_rfl c cl P.operators.models := by
    refine ⟨rfl, A.realization.comparison le_rfl, ?_, ?_⟩
    · intro s
      obtain ⟨hz, hn⟩ := L.ordinaryPlane_keys M ho s
      split
      · exact whole _ _ _ (hz ‹_›).1
      · exact (zeroRealization P.operators _ he (hn ‹_›).1).comparison (by decide)
    · intro s
      obtain ⟨hz, hn⟩ := L.ordinaryPlane_keys M ho s
      split
      · exact (zeroRealization P.operators _ he (hz ‹_›).2).comparison (by decide)
      · exact whole _ _ _ (hn ‹_›).2
  obtain ⟨hswap, hβ, _⟩ := L.arthurSigns X U.J
  have hn : U.Normalized D x Z.cuts := by
    apply Z.normalized
    refine (congrArg (fun z : ℂ => Z.Detects z) hβ).mpr ?_
    exact Standard.detects Z (Q.standard _ (Q.plane_of_whittaker rfl W)) rfl
  have sign : ∀ f, (D.L x).extendedTheta f = -Z.cuts f := fun f => by
    exact (hn f).trans ((congrArg (fun z : ℂ => z * Z.cuts f) hβ).trans (neg_one_mul _))
  let G : Index (Quadratic (localWeilGroup F)) := oddSO 1
  have htemp := ((L.row.boundary C G).2.2 hb hearly).2.2.2.2
  obtain ⟨hold, _, hbij, _⟩ := htemp G le_rfl _ (deligne_tempered _)
  have e : X.swap.original = G.key (plane _ false) := congrArg (fun φ => G.key φ) hswap
  have hOld : D.ECR1 X.swap.original ∧ D.ECR2 X.swap.original := by
    rw [e]
    exact hold.2
  have hfree : (B.packet X.swap.original).MultiplicityFree := by
    rw [e]
    exact fun _ _ eq => hbij.1 (Subtype.ext eq)
  obtain ⟨hm, hk, h1, h2, hw, ht'⟩ := ht
  have hp := U.principal_of_aubert D x le_rfl c Z.transport.inputTrace Z.cuts h1
    (Z.principalKeys hm hk) hOld.1 (L.presents none _)
  have hd := U.endoscopic_of_aubert D x le_rfl c cl h2
    (fun s => ⟨L.row.planeAlignment M U ho c cl hw s, ht' s⟩) hOld.2 (L.presents none)
  obtain ⟨h, _, hsign, hs⟩ := L.row.arthurShape h0
  have hr : L.row.Character x.G x.ψ :=
    ⟨⟨L.presents none x, fun j s => .inl (hsign j s)⟩,
      rows.relations h (fun s => (hs s).2.2.1) (fun s => (hs s).2.2.2) sign hp hd⟩
  have eq := (localIndex h0).2.2.2 (L.transfer none) x
  have hc : L.PointCharacter x.G x.ψ := ⟨hr.1, eq.1.mpr hr.2.1, eq.2.1.mpr hr.2.2⟩
  exact ⟨hr, hc, L.arthurTrace h0 hc, rows.main.multiplicityFree hfree,
    rows.main.prescribed h rows.duality, sign⟩

end PadicPlane
end Langlands.Endoscopy.Classification
