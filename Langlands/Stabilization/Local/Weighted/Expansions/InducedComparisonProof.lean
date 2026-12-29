import Langlands.Stabilization.Local.Weighted.Expansions.InducedComparison
import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicInductionProof

/-! # Comparing induced coefficients via complementary proper Levi spaces -/

noncomputable section
open Classical Filter Langlands.Endoscopy.Weighted.LogGerm Langlands.GMFamily
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z a b h

namespace InducedCase

variable {B : Tests.{u,v}} {q : Filter B.Index} {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {N : ℕ} {I I' : Type} [Fintype I] [Fintype I']
  {M : WeightedTransfer B W} {Q : CoefficientTransfer q M F I I'}
  {Y : EndoscopicRow.{u,v,w,x,y} Q N} {O : OrbitalWeights.{u,v,w,x,y,z} Y}
  {δ : stableFibre Q.p' Q.s} (U : InducedCase.{u,v,w,x,y,z,a,b,h} O δ)

theorem proper (l : U.D.levis) : l.val ≠ U.D.aG := by
  intro he
  have hd := (Finset.mem_filter.mp l.property).2
  rw [he] at hd
  have hb := (dDescent_ne_zero_iff U.D.hGM U.D.hMR le_rfl).mp hd
  have h := (LinearEquiv.ofBijective _ hb).finrank_eq
  have ha := Submodule.finrank_add_inf_finrank_orthogonal (U.D.hGM.trans U.D.hMR)
  have hm := Submodule.finrank_add_inf_finrank_orthogonal U.D.hGM
  have hlt := Submodule.finrank_lt_finrank_of_lt U.strict
  rw [inf_comm] at hm ha
  omega

private theorem same_induction (γ : geometricAt U.A U.p) :
    induceAt U.p q U.C.constant U.C.supported γ = induceAt U.p q U.orbits.r U.orbits.hr γ := by
  apply Subtype.ext
  change U.C.constant.dualMap γ.val = U.orbits.r.dualMap γ.val
  rw [U.same]

private theorem transport (l : U.D.levis) (J' : Submodule ℤ (U.K → ℤ))
    (x : (U.X l).Ambient J') :
    U.C.transport U.R l (includeGerm _ _ x) = U.orbits.transport U.R l J' x := by
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy]
    exact (map_add (U.orbits.transport U.R l J') x y).symm
  | tmul g v =>
    obtain ⟨γ, rfl⟩ := (orbitalAnn U.p (U.X l).r).mkQ_surjective v
    change U.R l g.val ⊗ₜ[ℂ] (orbitalAnn q Y.r).mkQ
      (induceAt U.p q U.C.constant U.C.supported γ) = _
    rw [U.same_induction]
    rfl

theorem compare_rho (hN : 0 < N) (hl : U.ProperComparison)
    (J : Submodule ℤ (I → ℤ)) (hs : U.StableInduction J) :
    rhoEndoscopicJ Y J δ = O.rho J (Q.fibre δ) := by
  have hinj : Function.Injective (includeGerm (rationalU F N Y.S Y.n J)
      (geometricAt B q ⧸ orbitalAnn q Y.r)) :=
    Module.Flat.rTensor_preserves_injective_linearMap _ (Submodule.subtype_injective _)
  apply hinj
  rw [← U.induced, U.C.regroup U.R J U.τ hs, U.C.transfer_induce, U.same_induction]
  refine Eq.trans ?_ (U.orbits.ordinary_induction hN U.restricts J (U.P.fibre U.τ)).symm
  refine Finset.sum_congr rfl fun l _ => congrArg (_ • ·) ?_
  apply Finset.sum_congr rfl
  intro J' hj
  have hj' : J' ∈ classes (U.X l).S (U.X l).n := by
    rw [(U.C.roots.2.2 l).1, (U.C.roots.2.2 l).2]
    exact (Finset.mem_filter.mp hj).1
  rw [hl l (U.proper l) J' hj', U.transport]
  rfl

end InducedCase

theorem inducedComparison : InducedComparisonStatement.{u,v,w,x,y,z,a,b,h} := by
  intro B q W _ _ F _ _ _ _ _ N hN I I' _ _ M Q Y O δ U
  exact ⟨U.proper, U.compare_rho hN⟩

end Langlands.Stabilization.Local.Weighted.Expansions
