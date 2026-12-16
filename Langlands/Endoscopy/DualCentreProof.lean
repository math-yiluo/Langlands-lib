import Langlands.Endoscopy.DualTorus
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Characters of the integral coroot quotient -/

namespace Langlands.Endoscopy

open Nonstandard Multiplicative

universe u v w

variable (D : BasedDatum)

/-- Characters trivial on the coroots factor uniquely through the coroot quotient. -/
theorem dualCentrePull_bijective : Function.Bijective (dualCentrePull D) := by
  constructor
  · intro χ ψ h
    apply MonoidHom.ext
    intro q
    obtain ⟨y, hy⟩ := (D.datum.corootSpan ℤ).mkQ_surjective q.toAdd
    change χ (ofAdd q.toAdd) = ψ (ofAdd q.toAdd)
    rw [← hy]
    exact DFunLike.congr_fun (congrArg Subtype.val h) (ofAdd y)
  · intro κ
    let f : D.Y →ₗ[ℤ] Additive ℂˣ := κ.val.toAdditiveRight.toIntLinearMap
    have hf : D.datum.corootSpan ℤ ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact congrArg Additive.ofMul (κ.property i)
    exact ⟨((D.datum.corootSpan ℤ).liftQ f hf).toAddMonoidHom.toMultiplicativeLeft,
      Subtype.ext (MonoidHom.ext fun _ => rfl)⟩

/-- Evaluation at all representatives gives the same topology as evaluation at all classes. -/
theorem dualCentrePull_topology :
    evaluationTopology (DualCentreLattice D) =
      TopologicalSpace.induced (fun χ => (dualCentrePull D χ).val) (evaluationTopology D.Y) := by
  unfold evaluationTopology
  rw [induced_compose, induced_to_pi, induced_to_pi]
  symm
  exact Function.Surjective.iInf_congr _ (D.datum.corootSpan ℤ).mkQ_surjective (fun _ => rfl)

/-- The Weyl action fixes each character trivial on coroots. -/
theorem dualAction_weyl_dualCentre (w : D.datum.weylGroup) (κ : dualCentre D) :
    dualAction D w.val κ.val = κ.val := by
  obtain ⟨a, ha⟩ := w
  change dualAction D a κ.val = κ.val
  induction ha using RootPairing.weylGroup.induction with
  | mem i =>
    apply MonoidHom.ext
    intro y
    change κ.val (ofAdd (D.datum.coreflection i y.toAdd)) = κ.val (ofAdd y.toAdd)
    rw [RootPairing.coreflection_apply, ofAdd_sub, ofAdd_zsmul, map_div, map_zpow,
      κ.property i, one_zpow, div_one]
  | one => rfl
  | mul a b _ _ ha hb => rw [map_mul, MulAut.mul_apply, hb, ha]

/-- A datum automorphism permutes the coroots contravariantly. -/
theorem dualAction_mem_dualCentre_iff (a : D.datum.Aut) (κ : DualTorus D) :
    dualAction D a κ ∈ dualCentre D ↔ κ ∈ dualCentre D := by
  rw [mem_dualCentre, mem_dualCentre]
  simp only [dualAction_apply, RootPairing.Equiv.coweightEquiv_apply,
    RootPairing.Hom.coroot_coweightMap_apply]
  exact (a.indexEquiv.symm.surjective.forall
    (p := fun i => κ (ofAdd (D.datum.coroot i)) = 1)).symm

/-- The inverse of the coweight map gives the left action on the integral quotient. -/
theorem dualCentre_lattice_action :
    ∃ ρ : D.datum.Aut →* (DualCentreLattice D ≃ₗ[ℤ] DualCentreLattice D),
      (∀ a y, ρ a ((D.datum.corootSpan ℤ).mkQ y) =
        (D.datum.corootSpan ℤ).mkQ (a.coweightEquiv.symm y)) ∧
      ∀ a χ, dualAction D a (dualCentrePull D χ).val =
        (dualCentrePull D (χ.comp (ρ a).symm.toAddMonoidHom.toMultiplicative)).val := by
  let L := D.datum.corootSpan ℤ
  have hL (a : D.datum.Aut) : L.map a.coweightEquiv.toLinearMap = L := by
    change (Submodule.span ℤ (Set.range D.datum.coroot)).map a.coweightMap = _
    rw [Submodule.map_span, ← Set.range_comp, a.coroot_coweightMap,
      a.indexEquiv.symm.surjective.range_comp]
  let ρ : D.datum.Aut →* (DualCentreLattice D ≃ₗ[ℤ] DualCentreLattice D) :=
    { toFun := fun a => (Submodule.Quotient.equiv L L a.coweightEquiv (hL a)).symm
      map_one' := by
        apply LinearEquiv.symm_bijective.injective
        apply LinearEquiv.ext
        intro q
        obtain ⟨y, rfl⟩ := L.mkQ_surjective q
        rfl
      map_mul' := by
        intro a b
        apply LinearEquiv.symm_bijective.injective
        apply LinearEquiv.ext
        intro q
        obtain ⟨y, rfl⟩ := L.mkQ_surjective q
        rfl }
  exact ⟨ρ, fun _ _ => rfl, fun _ _ => MonoidHom.ext fun _ => rfl⟩

/-- The dual centre is the character group of the integral coroot quotient,
with its evaluation topology and the induced action of datum automorphisms. -/
theorem dualCentreStatement : DualCentreStatement.{u,v,w} := by
  intro D
  exact ⟨dualCentrePull_bijective D, dualCentrePull_topology D, dualAction_weyl_dualCentre D,
    dualAction_mem_dualCentre_iff D, dualCentre_lattice_action D⟩

end Langlands.Endoscopy
