import Langlands.Endoscopy.CoTempered.MixedComparison

/-! # Proof of the comparison data of AGIKMS Lemma 4.4.4 -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR
open scoped Classical

universe u v w i g r o a

namespace MixedComparison
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K}

/-- On one factor: `J.realize` at the identity component of the normalized packet sum of
a key presenting the factor, evaluated on a connected test, is the transformed value of the
factor packet, when the factor duality and signs are those of `J` and the virtual characters
of the key are the signed characters of the duals on connected tests. -/
private theorem factor_eq (J : B.Duality) (k : Key K) {P Q : ECR.Parameter.{u,v,w,i} B.C}
    (e : B.P k = P) (hQ : Q.group = P.group)
    (L : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S P) (hL : HEq L (B.packet k))
    (dual : B.S.Irr P.group ≃ B.S.Irr Q.group) (sign : B.S.Irr P.group → ℂ)
    (hd : ∀ π, HEq (dual π) (J.dual _ π)) (hs : sign = J.sign _)
    (hv : ∀ π (f : B.S.ConnectedTest (B.P k).group),
      J.virtual (B.P k) 0 π f.val = J.sign _ π * B.S.theta _ (J.dual _ π) f.val)
    (f : B.S.ConnectedTest Q.group) (f' : B.S.ConnectedTest (B.P k).group) (hf : HEq f' f) :
    J.realize (B.P k) 0 (B.S.virtualPacket (B.P k) (B.packet k) (0 + (B.P k).sArthur)) f'.val =
      MixedPairing.transformed (Q := Q) L dual sign f := by
  subst e hs
  obtain rfl := eq_of_heq hL
  rw [PacketTable.Duality.realize_virtualPacket, zero_add]
  unfold MixedPairing.transformed
  congr 1
  simp only [ECR.Spectrum.weightedValue, MixedPairing.image, hv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ECR.Spectrum.realize_single]
  congr 2
  exact B.S.theta_heq hQ.symm (hd _).symm (B.S.connected_val_heq hQ.symm hf)

/-- At the key `y`: the normalized signed weighted value of the packet of `y` on a test at
`x` is `J.realize` at `s` of the normalized packet sum of `y`, evaluated on the transported
test. -/
private theorem left_eq (J : B.Duality) {y x : Key K} (hg : (B.P x).group = (B.P y).group)
    (dual : B.S.Irr (B.P y).group ≃ B.S.Irr (B.P x).group)
    (hdual : ∀ π, HEq (dual π) (J.dual _ π)) (s : A (B.P y).I) (f : B.S.Test (B.P x).group)
    (hv : ∀ π, J.virtual (B.P y) s π (hg ▸ f) =
      J.sign _ π * B.S.theta _ (J.dual _ π) (hg ▸ f)) :
    (↑(B.C.kind (B.P y).group).index : ℂ)⁻¹ * B.S.weightedValue (B.packet y)
      (MixedPairing.image dual (J.sign _))
      ((B.P y).family.centralRelations.mkQ (s + (B.P y).sArthur)) f =
    J.realize (B.P y) s (B.S.virtualPacket (B.P y) (B.packet y) (s + (B.P y).sArthur))
      (hg ▸ f) := by
  rw [PacketTable.Duality.realize_virtualPacket]
  congr 1
  simp only [ECR.Spectrum.weightedValue, MixedPairing.image, hv]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ECR.Spectrum.realize_single]
  congr 2
  exact B.S.theta_heq hg (hdual _) (eqRec_heq _ _).symm

end MixedComparison

theorem mixedComparison : MixedComparisonStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D J y x hg move dual hdual htw pos neg hgp hgn hpd hps hnd hns hdec htrans
    hA h2 hvy hvp hvn
  refine ⟨fun he => ?_, ?_⟩
  · obtain ⟨hct, t, t', ⟨a⟩, ⟨a'⟩, hd, hs⟩ := htw he
    refine ⟨⟨hct, t, t', a, a', ?_⟩⟩
    intro π
    simp only [MixedPairing.image, Finsupp.mapDomain_single, hd, hs]
  · intro s f hf
    obtain ⟨n, t, h, hsum, hj⟩ := hdec s f hf
    refine ⟨n, t, h, hsum, hj, ?_⟩
    have hWV : ∀ g : B.S.Test (B.P x).group,
        B.S.weightedValue (B.packet y) (MixedPairing.image dual (J.sign (B.P y).group))
          ((B.P y).family.centralRelations.mkQ (s + (B.P y).sArthur)) g =
        ∑ i, (B.packet y).pairing i ((B.P y).family.centralRelations.mkQ (s + (B.P y).sArthur)) *
          (J.sign (B.P y).group ((B.packet y).label i) *
            B.S.theta (B.P x).group (dual ((B.packet y).label i)) g) := by
      intro g
      simp only [ECR.Spectrum.weightedValue, MixedPairing.image]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ECR.Spectrum.realize_single]
    have prem : ∀ f, B.S.Support (B.P y) s f → ∀ t, (D.E y s).Matches f t →
        B.S.realize _ (B.S.virtualPacket (B.P y) (B.packet y) (s + (B.P y).sArthur)) f =
          B.S.realize _ (B.S.virtualPacket (B.P (D.choice y s).pos.key)
              (B.packet (D.choice y s).pos.key) (0 + (B.P (D.choice y s).pos.key).sArthur))
            ((D.choice y s).pos.atKey rfl t.1).val *
          B.S.realize _ (B.S.virtualPacket (B.P (D.choice y s).neg.key)
              (B.packet (D.choice y s).neg.key) (0 + (B.P (D.choice y s).neg.key).sArthur))
            ((D.choice y s).neg.atKey rfl t.2).val := by
      intro f hs t hm
      rw [ECR.Spectrum.realize_virtualPacket_add, ECR.Spectrum.realize_virtualPacket_add,
        ECR.Spectrum.realize_virtualPacket_add, ← h2 s f hs t hm]
      exact congrArg₂ (· * ·)
        (B.S.connectedValue_heq (D.choice y s).pos.eq.symm (eqRec_heq _ _) (eqRec_heq _ _).symm)
        (B.S.connectedValue_heq (D.choice y s).neg.eq.symm (eqRec_heq _ _) (eqRec_heq _ _).symm)
    calc _ = ∑ j, (↑(B.C.kind (B.P y).group).index : ℂ)⁻¹ *
          B.S.weightedValue (B.packet y) (MixedPairing.image dual (J.sign (B.P y).group))
            ((B.P y).family.centralRelations.mkQ (s + (B.P y).sArthur)) (t j) := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [hWV]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          congr 2
          exact hsum _
      _ = _ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          obtain ⟨hsx, hm⟩ := hj j
          obtain ⟨hsy, h', hm', h1, h2'⟩ := htrans s (t j) (h j) hsx hm
          refine (MixedComparison.left_eq J hg dual hdual s (t j)
            (fun π => hvy s π _ hsy)).trans
            ((hA s _ _ _ prem _ hsy h' hm').trans (congrArg₂ (· * ·) ?_ ?_))
          · exact MixedComparison.factor_eq J _ (D.choice y s).pos.eq (hgp s) _ (eqRec_heq _ _)
              (pos s).dual (pos s).sign (hpd s) (hps s) (hvp s) (h j).1 _
              ((eqRec_heq _ _).trans h1)
          · exact MixedComparison.factor_eq J _ (D.choice y s).neg.eq (hgn s) _ (eqRec_heq _ _)
              (neg s).dual (neg s).sign (hnd s) (hns s) (hvn s) (h j).2 _
              ((eqRec_heq _ _).trans h2')

end Langlands.Endoscopy.CoTempered
