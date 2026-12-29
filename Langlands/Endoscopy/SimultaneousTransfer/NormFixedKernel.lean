import Langlands.Endoscopy.SimultaneousTransfer.NormFamily
import Langlands.Stabilization.Descent.NormParametersProof

/-! # Ambiguity of a fixed torus coordinate in the norm diagram -/
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open private Langlands.Stabilization.Descent.NormParameters.torus_power
  Langlands.Stabilization.Descent.NormParameters.restrict_β
  Langlands.Stabilization.Descent.NormParameters.finite_roots
  from Langlands.Stabilization.Descent.NormParametersProof
open private centralizer_iff_fixed from Langlands.Endoscopy.SimultaneousTransfer.NormFamily

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000
set_option synthInstance.maxHeartbeats 100000

namespace NormChart
variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] {α : G ≅ G} {θ : H ≅ H}
  (N : NormChart α θ)
local notation "aT" => rationalPoints.map (CommGroupScheme.groupHom N.a.torusIso.hom)

/-- Image in the source group of the fixed points in the kernel of the torus norm. -/
def fixedKernel : Set (rationalPoints G) :=
  N.sourceT '' {s | N.ξPoints s = 1 ∧ aT s = s}

theorem finite_fixedKernel (hα : ∃ n : ℕ, 0 < n ∧ ∃ r : rationalPoints G,
    (fun a : G ≅ G => a ≪≫ α)^[n] (Iso.refl G) = G.innerIso r) : N.fixedKernel.Finite := by
  obtain ⟨k, hk, u, hu⟩ :=
    Langlands.Stabilization.Descent.NormParameters.torus_power N hα
  have : Mono N.P.inclusion.hom.hom := N.P.isMaximalTorus.2.1.mono_overHom
  have per (s : rationalPoints N.P.torus.toGrp) : (aT)^[k] s = s := by
    have res (n : ℕ) : N.sourceT ((aT)^[n] s) =
        (rationalPoints.map (adjointAt α N.e).hom)^[n] (N.sourceT s) := by
      induction n with
      | zero => rfl
      | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
          ← Langlands.Stabilization.Descent.NormParameters.restrict_β, ih]
    apply (cancel_mono N.P.inclusion.hom.hom).mp
    change N.sourceT ((aT)^[k] s) = N.sourceT s
    rw [res, hu, ((Commute.all u s).map N.sourceT).eq, mul_inv_cancel_right]
  apply Set.Finite.image
  refine (Langlands.Stabilization.Descent.NormParameters.finite_roots N.P.isSplitTorus hk 1).subset ?_
  intro s hs
  obtain ⟨h, hs⟩ := hs
  obtain ⟨t, ht⟩ := (N.kernel s).mp h
  have eq (n : ℕ) : s ^ n * (aT)^[n] t = t := by
    induction n with
    | zero => simp
    | succ n ih =>
      have e := congrArg (aT) ih
      rw [map_mul, map_pow, hs] at e
      rw [pow_succ', Function.iterate_succ_apply', mul_assoc, e, ht, inv_mul_cancel_right]
  have e := eq k
  rw [per] at e
  exact mul_right_cancel (e.trans (one_mul _).symm)

theorem fixed_coordinate (x p h : rationalPoints G) (t s : rationalPoints N.P.torus.toGrp)
    (hx : (rationalTwist α).conj x (N.sourceT t * N.e) = p)
    (hh : h ∈ (rationalTwist α).centralizer p) (hs : x * h * x⁻¹ = N.sourceT s) :
    aT s = s := by
  have hz : N.sourceT s ∈ (rationalTwist α).centralizer (N.sourceT t * N.e) := by
    change (rationalTwist α).conj _ _ = _
    rw [← hs, TwistedSpace.conj_mul, TwistedSpace.conj_mul, hx,
      show (rationalTwist α).conj h p = p from hh, ← hx, ← TwistedSpace.conj_mul,
      mul_inv_cancel, ParabolicChart.conj_one]
  rw [centralizer_iff_fixed, mem_endomorphismFixedSubgroup] at hz
  have : Mono N.P.inclusion.hom.hom := N.P.isMaximalTorus.2.1.mono_overHom
  apply (cancel_mono N.P.inclusion.hom.hom).mp
  change (s ≫ N.P.inclusion.hom.hom) ≫ _ = s ≫ N.P.inclusion.hom.hom at hz
  rw [Category.assoc, ← Grp.comp_hom_hom, N.torus_square, Grp.comp_hom_hom,
    ← Category.assoc] at hz
  exact hz

theorem mul_inv_mem_fixedKernel {s r : rationalPoints N.P.torus.toGrp}
    (hs : aT s = s) (hr : aT r = r) (he : N.ξPoints s = N.ξPoints r) :
    N.sourceT s * (N.sourceT r)⁻¹ ∈ N.fixedKernel := by
  exact ⟨s * r⁻¹, ⟨by rw [map_mul, map_inv, he, mul_inv_cancel],
    by rw [map_mul, map_inv, hs, hr]⟩, by rw [map_mul, map_inv]⟩

end NormChart
end Langlands.Endoscopy.SimultaneousTransfer
