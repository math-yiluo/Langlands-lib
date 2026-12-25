import Langlands.Endoscopy.Tempered.CentralExchangeStatement
import Langlands.Endoscopy.Classification.LocalAubertTransfer

/-! # Matching and stable values under the central shift -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet HarmonicAnalysis
open scoped Classical

universe u v w i g r o a

namespace InducedLabels
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x y : Key K}

open Parameter Parameter.LocalKind _root_.Matrix in
theorem key_of_blocks (ss : PacketTable.SemisimpleParameters K) (hp : ∀ p, B.Presents p)
    (hg : y.G = x.G) (hb : (B.P y).blocks = (B.P x).blocks) : y = x := by
  obtain ⟨G, hG, φ⟩ := x
  obtain ⟨H, hH, ψ⟩ := y
  change H = G at hg
  subst H
  obtain ⟨ρ, hρ, trρ⟩ := (hp ⟨G, hG, φ⟩).1
  obtain ⟨τ, hτ, trτ⟩ := (hp ⟨G, hG, ψ⟩).1
  have he : (matrixObject τ.val).representation.character =
      (matrixObject ρ.val).representation.character := by
    funext z
    change LinearMap.trace ℂ _ (toLin' (τ.val z).val) =
      LinearMap.trace ℂ _ (toLin' (ρ.val z).val)
    rw [trace_toLin'_eq, trace_toLin'_eq, trτ, trρ, hb]
  obtain ⟨f⟩ := GaloisRepresentation.QuadraticFrobeniusPatching.equiv_of_character_eq
    (ss G hG τ) (ss G hG ρ) he
  refine congrArg (fun a : G.Param => Key.mk G hG a) (Subtype.ext ?_)
  change ψ.val = φ.val
  rw [← hτ, ← hρ]
  let m : ComplexGL G.degree := GeneralLinearGroup.toLin.symm
    (LinearMap.GeneralLinearGroup.ofLinearEquiv f.toLinearEquiv)
  refine Quotient.sound ⟨m, fun z => ?_⟩
  change m * τ.val z = ρ.val z * m
  apply GeneralLinearGroup.toLin.injective
  rw [map_mul, map_mul, show GeneralLinearGroup.toLin m = _ from
    GeneralLinearGroup.toLin.apply_symm_apply _]
  exact Units.ext (f.isIntertwining' z)

private theorem side_key (ss : PacketTable.SemisimpleParameters K) (hp : ∀ p, B.Presents p)
    {M N : Multiset B.C.Block} (p : B.Side x M) (q : B.Side x N)
    (hg : q.key.G = p.key.G) (hη : q.factor.eta = p.factor.eta) (hN : N = M) :
    q.key = p.key := by
  apply key_of_blocks ss hp hg
  rw [p.eq, q.eq, p.factor.twisted, q.factor.twisted, hη, hN]

private theorem sides {C : ECR.Catalog.{u,v,w}} (P : ECR.Parameter.{u,v,w,i} C)
    (h : P.bad = 0) (s : A P.I) :
    P.plus (s + z _) = P.minus s ∧ P.minus (s + z _) = P.plus s := by
  have h₀ : ∀ b : ZMod 2, b + 1 = 0 ↔ b ≠ 0 := by decide
  have h₁ : ∀ b : ZMod 2, b + 1 ≠ 0 ↔ b = 0 := by decide
  simp only [ECR.Parameter.plus, ECR.Parameter.minus, h, zero_add, Multiset.map_zero,
    add_zero, Pi.add_apply, z, h₀, h₁, and_self]

private theorem central_det (h : (B.P x).bad = 0) (hk : B.C.kind (B.P x).group = .evenO) :
    (B.P x).family.det (z _) = 0 := by
  rw [B.kind, B.group_eq] at hk
  have hd : (x.G.degree : ZMod 2) = 0 := by
    generalize x.G = G at *
    cases G <;> simp_all only [Index.kind, Index.degree, Nat.cast_mul, Nat.cast_ofNat,
      CharTwo.two_eq_zero, zero_mul, reduceCtorEq]
  rw [← B.degree, ECR.Catalog.dimension, ECR.Parameter.blocks, ECR.Catalog.expand, h,
    zero_add, Multiset.map_zero, add_zero, Multiset.map_map] at hd
  change ((∑ j, B.C.dim ((B.P x).block j) : ℕ) : ZMod 2) = 0 at hd
  simpa [GoodFamily.det, dimParity, ECR.Parameter.family, z] using hd

private theorem exchange_test {M N : Multiset B.C.Block} (p : B.Side x M) (q : B.Side x N)
    (hk : q.key = p.key) (t : B.S.ConnectedTest p.factor.param.group) :
    ∃ t' : B.S.ConnectedTest q.factor.param.group,
      HEq (p.atKey rfl t).val (q.atKey rfl t').val ∧
      B.S.connectedValue p.factor.param (p.eq ▸ B.packet p.key) t =
        B.S.connectedValue q.factor.param (q.eq ▸ B.packet q.key) t' := by
  have he : p.factor.param = q.factor.param :=
    p.eq.symm.trans ((congrArg B.P hk.symm).trans q.eq)
  let t' := cast (congrArg (fun P => B.S.ConnectedTest (ECR.Parameter.group P)) he) t
  have ht : HEq t t' := (cast_heq _ _).symm
  refine ⟨t', ?_, B.S.connectedValue_heq he ?_ ht⟩
  · apply B.S.connected_val_heq (congrArg (fun k => (B.P k).group) hk.symm)
    exact (eqRec_heq _ _).trans (ht.trans (eqRec_heq _ _).symm)
  · have hpkt {a b : Key K} (e : a = b) : HEq (B.packet a) (B.packet b) := by
      subst b
      rfl
    exact (eqRec_heq _ _).trans ((hpkt hk.symm).trans (eqRec_heq _ _).symm)

private theorem reverse_matches {L H J : LocalGroup.{g}} {O : LocalGroup.OrderedOrbits L H J}
    {f : SchwartzBruhat L.X} {p : SchwartzBruhat H.X} {q : SchwartzBruhat J.X}
    (h : O.Matches f (SchwartzBruhat.tensor p q)) :
    (reverseOrbits O).Matches f (SchwartzBruhat.tensor q p) := by
  intro γ
  change L.orbital (O.source γ) f = _
  rw [h γ]
  simp only [LocalGroup.OrderedOrbits.target, Distribution.tensor_apply_tensor, reverseOrbits]
  exact mul_comm _ _

end InducedLabels

open InducedLabels PacketTable.Transfers

set_option maxHeartbeats 1800000 in
theorem centralExchange : CentralExchangeStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D x q ss hp hbad he
  have hd := central_det hbad
  refine ⟨hd, ?_⟩
  intro s hs f hf t ht
  let d := D.choice x s
  let d' := D.choice x (s + z _)
  obtain ⟨hg, hg', hη, hη', Y, Z, hy, hz, ho⟩ := he s hs
  obtain ⟨h₁, h₂⟩ := sides _ hbad s
  have hpos := side_key ss hp d.neg d'.pos hg hη h₁
  have hneg := side_key ss hp d.pos d'.neg hg' hη' h₂
  obtain ⟨v, hv, hv'⟩ := exchange_test d.neg d'.pos hpos t.2
  obtain ⟨u, hu, hu'⟩ := exchange_test d.pos d'.neg hneg t.1
  have hf' : B.S.Support (B.P x) (s + z _) f := by
    intro hk
    simpa only [GoodFamily.plus, LinearMap.mem_ker, map_add, hd hk, add_zero] using hf hk
  refine ⟨⟨v, u⟩, (hz _ hf' _).mpr ?_, ?_⟩
  · exact ho.matches HEq.rfl hv hu (reverse_matches ((hy f hf t).mp ht))
  · exact (congrArg₂ (· * ·) hv'.symm hu'.symm).trans (mul_comm _ _)

end Langlands.Endoscopy.Tempered
