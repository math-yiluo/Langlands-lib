import Langlands.Endoscopy.CoTempered.MixedFactorComparison

/-! # Proof of the factor comparison of AGIKMS Lemma 4.4.4 (1) for two ordered sides -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR
open scoped Classical

universe u v w i g r o a

namespace MixedFactorComparison
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
  {B : PacketTable.{u,v,w,i,g,r,o} K}

/-- On one factor: the dual of the normalized packet sum of a key presenting the factor,
evaluated on a connected test, is the transformed value of the factor packet, when the
factor duality and signs are those of `J` and the virtual characters of the key are the
signed characters of the duals on connected tests. -/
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

end MixedFactorComparison

theorem mixedFactorComparison : MixedFactorComparisonStatement.{u,v,w,i,g,r,o,a} := by
  intro W _ _ K B D J x y L M source target hg dual β T hdual h1s h1t hA hsurj hkey hv t
  obtain ⟨f, hm⟩ := hsurj t
  obtain ⟨f', hm', hT⟩ := hkey f t hm
  have prem : ∀ f t, (D.L source.key).matching (D.L source.key).principal f t →
      (D.L source.key).extendedTheta f = B.S.realize _ (B.S.virtualPacket (B.P source.key)
        (B.packet source.key) (0 + (B.P source.key).sArthur)) t.val := by
    intro f t hm
    rw [ECR.Spectrum.realize_virtualPacket_add]
    exact h1s f t hm
  calc MixedPairing.transformed (P := source.factor.param) (Q := target.factor.param)
        (source.eq ▸ B.packet source.key) dual (J.sign _) t
      = J.realize (B.P source.key) 0 (B.S.virtualPacket (B.P source.key)
          (B.packet source.key) (0 + (B.P source.key).sArthur))
          (source.atKey rfl (cast (congrArg B.S.ConnectedTest hg) t)).val :=
        (MixedFactorComparison.factor_eq J source.key source.eq hg _ (eqRec_heq _ _) dual
          (J.sign _) hdual rfl hv t _ ((eqRec_heq _ _).trans (cast_heq _ _))).symm
    _ = T f := (hA _ prem f _ hm).symm
    _ = β * (D.L target.key).extendedTheta f' := hT
    _ = β * B.S.connectedValue target.factor.param (target.eq ▸ B.packet target.key) t := by
        rw [h1t f' _ hm']
        exact congrArg (β * ·)
          (B.S.connectedValue_heq target.eq (eqRec_heq _ _).symm (eqRec_heq _ _))

end Langlands.Endoscopy.CoTempered
