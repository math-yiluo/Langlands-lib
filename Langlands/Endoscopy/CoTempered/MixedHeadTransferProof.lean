import Langlands.Endoscopy.CoTempered.MixedHeadTransfer

/-! # Proof of the two-factor mixed trace identity -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR Whittaker TwistedGL
open MeasureTheory BaseChange HarmonicAnalysis
universe u v w i g r o a
namespace MixedHead
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : PacketTable.Transfers.{u,v,w,i,g,r,o,a} B}
    {y z : Key K}

theorem PrincipalSequence.add (R : PrincipalSequence D y z) (h : MixedKernelStatement.{g,r,r})
    (f : SchwartzBruhat (D.gl y).glGroup.X) : R.trace f =
      (D.L z).extendedTheta (Hecke.TestFunction.pullback R.e.symm.toHomeomorph f) +
      (D.L y).extendedTheta f := by
  have hd : IsAdmissible (kernelRep D y z R.e) :=
    isAdmissible_comp_continuousMulEquiv _ R.e (D.gl z).rep.property
  have ht := (h (D.gl y).glGroup.haar hd R.admissible (D.gl y).rep.property R.j R.q R.inj
    R.surj R.exact_seq R.irred R.nongeneric R.S R.T R.unique (D.gl y).extension R.descent).2
  rw [R.normalized] at ht
  refine (LinearMap.congr_fun ht f).trans (congrArg (· + (D.L y).extendedTheta f) ?_)
  refine (twistedDistribution_comp_equiv R.e (D.gl y).glGroup.haar _ (D.gl z).rep.property hd
    (D.gl z).extension.toLinearMap f).trans ?_
  let := R.e.isHaarMeasure_map (D.gl y).glGroup.haar
  have aux (ν : Measure (D.gl z).glGroup.X) [ν.IsHaarMeasure]
      (hν : ν = (D.gl z).glGroup.haar) :
      twistedDistribution ν _ (D.gl z).rep.property (D.gl z).extension.toLinearMap
        (Hecke.TestFunction.pullback R.e.symm.toHomeomorph f) =
      (D.L z).extendedTheta (Hecke.TestFunction.pullback R.e.symm.toHomeomorph f) := by
    subst ν
    rfl
  exact aux _ R.haar

private theorem atKey_eq {M : Multiset B.C.Block} (d : B.Side y M)
    (h : B.S.ConnectedTest d.factor.param.group) :
    B.S.connectedValue _ (B.packet d.key) (d.atKey rfl h) =
      B.S.connectedValue d.factor.param (d.eq ▸ B.packet d.key) h :=
  B.S.connectedValue_heq d.eq (eqRec_heq _ _).symm (eqRec_heq _ _)

private theorem value_eq {s : A (B.P y).I} (n : Bool) (h : (D.E y s).Tests) :
    (D.E y s).value h = stable D y s h n * stable D y s h (!n) := by
  have hp := atKey_eq (D.choice y s).pos h.1
  have hn := atKey_eq (D.choice y s).neg h.2
  cases n with
  | false => exact congrArg₂ (· * ·) hp.symm hn.symm
  | true => exact (congrArg₂ (· * ·) hp.symm hn.symm).trans (mul_comm _ _)

private theorem common_eq (e : z = y) (h : B.S.ConnectedTest (B.P z).group) :
    B.S.connectedValue _ (B.packet z) h = B.S.connectedValue _ (B.packet y) (e ▸ h) := by
  subst z
  rfl
end MixedHead

open MixedHead in
theorem mixedHeadTransfer : MixedHeadTransferStatement.{u,v,w,i,g,r,o,a} := by
  intro H W _ _ K B D y s z c n h k P hy hz ho
  have hu : stable D z c k (!n) = stable D y s h (!n) :=
    (common_eq P.common _).trans ((ho _ _ P.second).symm.trans (ho _ _ P.first))
  have ht : P.R.trace P.f = stable D z c k n + stable D y s h n :=
    (P.R.add H P.f).trans (congrArg₂ (· + ·) (hz _ _ P.kernel) (hy _ _ P.quotient))
  rw [value_eq n h, value_eq n k, ht, hu, add_mul, add_comm]

end Langlands.Endoscopy.CoTempered
