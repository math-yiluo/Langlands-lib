import Langlands.Stabilization.Conventions.CocycleStatement
import Mathlib.Tactic.Group

/-! # Independence of the prescription and the local central correction -/

set_option autoImplicit false
namespace Langlands.Stabilization.Conventions

open Endoscopy.Data Endoscopy.Parameter Endoscopy.Generic

universe u v t

private theorem change_prescription {W : Type u} [Group W] {L : MatrixLGroup W}
    {a b c : W → ComplexGL L.n} (hab : Cohomologous L a b) (hac : Cohomologous L a c) :
    Cohomologous L b c := by
  obtain ⟨z, hz, hb⟩ := hab
  obtain ⟨w, hw, hc⟩ := hac
  have hwz := (center L).mul_mem hw ((center L).inv_mem hz)
  refine ⟨w * z⁻¹, hwz, ?_⟩
  intro x hx
  have hm : x.1 * z⁻¹ * x.1⁻¹ ∈ L.dual := by
    have h := L.group.mul_mem (L.group.mul_mem hx
      (show (z⁻¹, (1 : W)) ∈ L.group from L.dual.inv_mem hz.1)) (L.group.inv_mem hx)
    change (x.1 * z⁻¹ * x.1⁻¹, x.2 * 1 * x.2⁻¹) ∈ L.group at h
    change (x.1 * z⁻¹ * x.1⁻¹, (1 : W)) ∈ L.group
    simpa using h
  have comm := Subgroup.mem_centralizer_iff.mp hwz.2 _ (L.dual.mul_mem hz.1 hm)
  rw [hc x hx, hb x hx, mul_assoc (a x.2), ← mul_assoc (z * _), comm]
  group

private theorem reverse_prescription {W : Type u} [Group W] {L : MatrixLGroup W}
    {a b : W → ComplexGL L.n} (hab : Cohomologous L a b) : Cohomologous L b a :=
  change_prescription hab ⟨1, (center L).one_mem, fun _ _ => by simp⟩

private theorem central_adjustment {W : Type u} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} (ha : IsCocycle L.toMatrixLGroup a)
    (D : EndoscopicDatum L a) : ∃ z ∈ center L.toMatrixLGroup,
      ∀ y ∈ D.group, ArthurCentralizes L a (z * (D.s * L.twist⁻¹)) y := by
  obtain ⟨z, hz, h⟩ := D.cohomologous
  refine ⟨z⁻¹, (center L.toMatrixLGroup).inv_mem hz, ?_⟩
  intro y hy
  have hc : D.s * y.1 * D.s⁻¹ = D.cocycle y.2 * y.1 := congrArg Prod.fst (D.conj y hy)
  have comm := Subgroup.mem_centralizer_iff.mp ((center L.toMatrixLGroup).inv_mem
    (ha.2.1 y.2)).2 _ (L.dual.mul_mem (L.dual.inv_mem hz.1) D.s_mem)
  apply Prod.ext
  · change z⁻¹ * (D.s * L.twist⁻¹) * ((a y.2)⁻¹ * (L.twist * y.1 * L.twist⁻¹)) *
        (z⁻¹ * (D.s * L.twist⁻¹))⁻¹ = y.1
    rw [← mul_assoc (z⁻¹ * _) (a y.2)⁻¹, comm]
    calc
      _ = (a y.2)⁻¹ * (z⁻¹ * (D.s * y.1 * D.s⁻¹) * z) := by group
      _ = y.1 := by
        rw [hc, h y (D.le hy), ← mul_assoc (z⁻¹) (a y.2 * _) y.1,
          ← mul_assoc (z⁻¹) (a y.2), Subgroup.mem_centralizer_iff.mp (ha.2.1 y.2).2 _
            (L.dual.inv_mem hz.1)]
        group
  · simp [arthurLTheta]

/-- Only the cohomology proofs change when altering the prescribed cocycle. -/
theorem twistingCocycle : TwistingCocycleStatement.{u, v, t} := by
  intro W _ _ L a ha
  refine ⟨central_adjustment ha, ?_⟩
  intro b hb
  constructor
  · intro hab
    let e : EndoscopicDatum L a ≃ EndoscopicDatum L b := {
      toFun D := { D with cohomologous := change_prescription hab D.cohomologous }
      invFun E := { E with cohomologous := change_prescription (reverse_prescription hab) E.cohomologous }
      left_inv _ := rfl
      right_inv _ := rfl }
    exact ⟨e, fun _ => ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl⟩⟩
  intro ι Wv _ _ f hab
  let e : GlobalEndoscopicDatum L a f ≃ GlobalEndoscopicDatum L b f := {
    toFun D := { D with isCocycle := hb
                        locallyCohomologous := fun i => change_prescription (hab i) (D.locallyCohomologous i) }
    invFun E := { E with isCocycle := ha
                         locallyCohomologous := fun i =>
                           change_prescription (reverse_prescription (hab i)) (E.locallyCohomologous i) }
    left_inv _ := rfl
    right_inv _ := rfl }
  refine ⟨e, fun D => ⟨rfl, rfl, rfl, fun _ _ => Iff.rfl, ?_⟩⟩
  intro i
  obtain ⟨z, hz, hc⟩ := central_adjustment (hb.weilPullback (f i)) ((e D).localize i)
  rw [center_weilPullback] at hz
  exact ⟨rfl, rfl, z, hz, hc⟩

end Langlands.Stabilization.Conventions
