import Langlands.Stabilization.Local.EndoscopicAssembly
import Langlands.Stabilization.Local.AlmostCompactProof
import Langlands.Stabilization.Geometric.LocalAlmostEpsilon
import Langlands.Endoscopy.SimultaneousTransferQuotient
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # Gluing compact inverse transfers at a uniform level -/

noncomputable section
open Classical

namespace Langlands.Stabilization.Local.TransferChart
open HarmonicAnalysis HarishChandraSchwartz Endoscopy.SimultaneousTransfer HeightChart

universe u v w t r s k z

variable {M : LeviChart.{u,v,w}} {D : Diagram.{u,w,t}} (P : TransferChart.{u,v,w,t,r} M D)
    {X : Type s} [AddCommGroup X] [Module ℂ X]

theorem transfer_injective : Function.Injective P.transfer := by
  intro x y h
  apply (orbitalQuotient M.orb.almost).2
  intro i
  have he : M.orb.component (M.orb.ht i) x = M.orb.component (M.orb.ht i) y :=
    P.coord.injective (P.image.1 (congrFun h (M.orb.ht i)))
  have hv := congrArg (M.orb.compact.eval i) he
  simpa only [Geometric.eval_component M.orb, point, ite_eq_left, one_mul] using hv

private theorem cut_eval (e : D.E) (j : (P.rows e).regular) (y : M.A)
    (f : SchwartzBruhat M.G) :
    (D.stable (D.top e)).eval j.val
      (P.T (P.coord (M.orb.compact.classOf (M.height.compactCut (point y) f))) e) =
    point y (P.ht e j.val) * (D.stable (D.top e)).eval j.val
      (P.T (P.coord (M.orb.compact.classOf f)) e) := by
  let T := (LinearMap.proj e).comp (P.T.comp P.coord.toLinearMap)
  change (D.stable (D.top e)).eval j.val (T _) = _ * (D.stable (D.top e)).eval j.val (T _)
  rw [P.matched e _ j, P.matched e _ j, Matching.row, Finsupp.linearCombination_apply,
    Finsupp.sum, LinearMap.sum_apply, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  change _ * M.orb.value i (M.height.compactCut _ f) = _
  rw [M.orb.atHeight, P.height e j i hi, mul_left_comm]

variable (Φ : X →ₗ[ℂ] (M.A → D.Extended))

private theorem compact_lift (x : X) (y : M.A) (h : Φ x y ∈ D.simultaneous) :
    ∃ a : M.orb.compact.Q, P.T (P.coord a) = D.forgetLevis (Φ x y) := by
  have hm : D.forgetLevis (Φ x y) ∈ LinearMap.range P.T := by
    rw [P.image.2.1]
    exact ⟨⟨Φ x y, h⟩, rfl⟩
  obtain ⟨b, hb⟩ := hm
  exact ⟨P.coord.symm b, by rw [P.coord.apply_symm_apply, hb]⟩

theorem lift_exists (h : P.Admissible Φ) (x : X) :
    ∃ a, ∀ y e, P.transfer a y e = Φ x y (D.top e) := by
  obtain ⟨hh, support, levels⟩ := h x
  choose L hL using levels
  obtain ⟨K, hK⟩ := P.bound L
  choose a ha using fun y => P.compact_lift Φ x y (hh y)
  choose f hf hfa using fun y => hK (a y) (fun e => by rw [ha]; exact hL e y)
  obtain ⟨g, hg, -⟩ := M.height.glue f ⟨K, hf⟩
  refine ⟨M.orb.almost.classOf g, fun y e => ?_⟩
  apply (P.determines e).eq_of_eval_eq
  intro j
  change (D.stable (D.top e)).eval j.val
    (P.T (P.coord (M.orb.compact.classOf (M.height.slice y g))) e) = _
  rw [hg, P.cut_eval, hfa, ha]
  change point y (P.ht e j.val) * (D.stable (D.top e)).eval j.val (Φ x y (D.top e)) = _
  by_cases hj : P.ht e j.val = y
  · rw [point, ite_eq_left hj, one_mul]
  · rw [support y e j hj, mul_zero]

/-- The endoscopic compact theta in the ordinary almost compact quotient. -/
def endoscopicTheta (h : P.Admissible Φ) : X →ₗ[ℂ] M.orb.almost.Q where
  toFun x := (P.lift_exists Φ h x).choose
  map_add' x y := by
    apply P.transfer_injective
    funext b e
    rw [map_add P.transfer, Pi.add_apply, Pi.add_apply, (P.lift_exists Φ h _).choose_spec,
      (P.lift_exists Φ h x).choose_spec, (P.lift_exists Φ h y).choose_spec, map_add]
    rfl
  map_smul' c x := by
    apply P.transfer_injective
    funext b e
    rw [RingHom.id_apply, map_smul P.transfer, Pi.smul_apply, Pi.smul_apply,
      (P.lift_exists Φ h _).choose_spec, (P.lift_exists Φ h x).choose_spec, map_smul]
    rfl

theorem assembly : AssemblyStatement.{u,v,w,t,r,s} := by
  intro M D P
  refine ⟨P.transfer_injective, ?_⟩
  intro X _ _ Φ h
  refine ⟨P.endoscopicTheta Φ h, fun x => (P.lift_exists Φ h x).choose_spec, ?_⟩
  intro θ hθ
  refine LinearMap.ext fun x => P.transfer_injective ?_
  funext y e
  exact (hθ x y e).trans ((P.lift_exists Φ h x).choose_spec y e).symm

theorem inductionStatement : InductionStatement.{u,v,w,t,r,s,k,z} := by
  intro M R D N P Q X _ _ J _ Y E _ _ _ aG aR aM aL Φ θ Ψ η p c hθ hη lift x
  apply Q.transfer_injective
  funext y e
  obtain ⟨b, q, hp, hq⟩ := lift e
  rw [hp, show (fun z => P.transfer (θ x) z b) = (fun z => Φ x z (D.top b)) from
    funext fun z => hθ x z b, hq, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun L _ => ?_
  rw [map_smul, Pi.smul_apply, Pi.smul_apply, hη L]

theorem endoscopicAssembly : EndoscopicAssemblyStatement.{u,v,w,t,r,s,k,z} :=
  ⟨assembly, inductionStatement⟩

end Langlands.Stabilization.Local.TransferChart
