import Langlands.Endoscopy.Weighted.AuxiliaryValue
import Langlands.Endoscopy.Weighted.TameLeviFibre
import Langlands.Endoscopy.Weighted.ToralCentralizersProof
import Langlands.Endoscopy.Weighted.ToralAlgorithm

/-! # Frobenius on the full fibre of a split auxiliary value -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo Langlands.Galois.FiniteField

variable {D : BasedDatum} {S T : Set D.I} {Ω : Type*} [Field Ω]

/-- The action of `f` on the coordinates of a regular point comes from an
elliptic element of the Levi Weyl group. -/
def ToralPoint.HasEllipticTwist (Y : ToralPoint D Ω) (S : Set D.I) (f : Ω → Ω) : Prop :=
  ToralRegular Y ∧ ∃ w ∈ leviWeyl D S, IsLeviElliptic S w ∧
    ∀ χ, f (Y χ) = weylPoint w Y χ

/-- Ambient regularity implies uniqueness of the Weyl element taking one
toral vector to another, even for elements from different Levi subgroups. -/
theorem weylPoint_unique {Y : ToralPoint D Ω} (hY : ToralRegular Y)
    (hW : IsUnit (Nat.card D.datum.weylGroup : Ω)) {u v : D.X ≃ₗ[ℤ] D.X}
    (hu : u ∈ leviWeyl D S) (hv : v ∈ leviWeyl D T)
    (he : weylPoint u Y = weylPoint v Y) : u = v := by
  apply inv_mul_eq_one.mp
  apply toralRegular_free Y hY hW (S := Set.univ) _
    (mul_mem (inv_mem (leviWeyl_le S hu)) (leviWeyl_le T hv))
  intro χ
  have h : Y (u.symm (v χ)) = Y (v.symm (v χ)) := DFunLike.congr_fun he (v χ)
  rwa [LinearEquiv.symm_apply_apply] at h

theorem ToralPoint.HasEllipticTwist.excludes {Y : ToralPoint D Ω} {f : Ω → Ω}
    (h : Y.HasEllipticTwist S f) (hW : IsUnit (Nat.card D.datum.weylGroup : Ω))
    (y : D.Y) (hT : ∀ r ∈ T, D.datum.root' r y = 0)
    (hy : ∃ r ∈ S, D.datum.root' r y ≠ 0)
    {v : D.X ≃ₗ[ℤ] D.X} (hv : ∀ χ, f (Y χ) = weylPoint v Y χ) :
    v ∉ leviWeyl D T := by
  intro hm
  obtain ⟨hr, w, hw, he, hf⟩ := h
  have heq := weylPoint_unique hr hW hw hm (LinearMap.ext fun χ => (hf χ).symm.trans (hv χ))
  exact he.not_mem y hT hy (heq.symm ▸ hm)

namespace LeviQuotientChart
variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
  {C : LeviQuotientChart D S P} {k K L : Type*} [Field k] [Field K] [Field L]
  [Algebra k K] [Algebra k L] [Algebra k Ω]

/-- Evaluating invariant polynomials commutes with changing the field of values. -/
theorem point_comp (C : LeviQuotientChart D S P) (e : L →ₐ[k] Ω) (X : ToralPoint D L) :
    C.point k (e.toRingHom.toAddMonoidHom.toIntLinearMap.comp X) = e.comp (C.point k X) := by
  have h : C.lift k (e.toRingHom.toAddMonoidHom.toIntLinearMap.comp X) =
      e.comp (C.lift k X) := by
    apply toralAlgHom_ext
    intro u
    obtain ⟨χ, rfl⟩ := C.weight.surjective u
    rw [AlgHom.comp_apply, lift_linear, lift_linear]
    rfl
  exact AlgHom.ext fun f => DFunLike.congr_fun h f.val

namespace AuxiliaryValue
variable [Finite K] [Algebra K L] [IsScalarTower k K L] [Finite L]
  [Finite ι] [Module.Free ℤ U] [Module.Finite ℤ U]

private theorem geometric [IsAlgClosed Ω] (a : C.AuxiliaryValue k K L)
    (j : K →ₐ[k] Ω) (hW : IsUnit (Nat.card D.datum.weylGroup : Ω))
    {Y : ToralPoint D Ω} (hY : C.point k Y = j.comp a.value) :
    Y.HasEllipticTwist S (fun x => x ^ Nat.card K) := by
  let := j.toRingHom.toAlgebra
  let i : L →ₐ[K] Ω := IsAlgClosed.lift
  let Z : ToralPoint D Ω := i.toRingHom.toAddMonoidHom.toIntLinearMap.comp a.vector
  have hZ : C.point k Z = j.comp a.value := by
    refine (C.point_comp (i.restrictScalars k) a.vector).trans ?_
    apply AlgHom.ext
    intro f
    change i (C.point k a.vector f) = j (a.value f)
    rw [← a.image, i.commutes]
    rfl
  have hd : (j.comp a.value) (rootDiscriminant k P) ≠ 0 :=
    (map_ne_zero_iff j j.injective).mpr a.discriminant
  have ho := (C.regularFibres_of_unit k hW _ hd).2 Z Y hZ hY
  obtain ⟨u, hu, rfl⟩ := toralOrbit_eq_iff.mp ho
  refine ⟨?_, u * a.w * u⁻¹, mul_mem (mul_mem hu a.mem) (inv_mem hu), a.elliptic.conj hu, ?_⟩
  · have hm := leviWeyl_le S hu
    rw [leviWeyl_univ] at hm
    obtain ⟨g, rfl⟩ := hm
    intro r
    obtain ⟨s, rfl⟩ := g.val.indexEquiv.surjective r
    change weylPoint g.val.weightEquiv Z _ ≠ 0
    rw [weylPoint_root]
    exact (map_ne_zero_iff i i.injective).mpr (a.regular s)
  · intro χ
    rw [← weylPoint_mul, inv_mul_cancel_right, weylPoint_mul]
    change i (a.vector (u.symm χ)) ^ Nat.card K = i (weylPoint a.w a.vector (u.symm χ))
    rw [← map_pow, ← arithmetic_apply K L, a.frobenius]

/-- Every lift over any extension of the residue field is ambient regular
and has an elliptic arithmetic Frobenius twist. -/
theorem fibre (a : C.AuxiliaryValue k K L) (j : K →ₐ[k] Ω)
    (hW : IsUnit (Nat.card D.datum.weylGroup : Ω))
    {Y : ToralPoint D Ω} (hY : C.point k Y = j.comp a.value) :
    Y.HasEllipticTwist S (fun x => x ^ Nat.card K) := by
  let e := IsScalarTower.toAlgHom k Ω (AlgebraicClosure Ω)
  have hu : IsUnit (Nat.card D.datum.weylGroup : AlgebraicClosure Ω) := by
    simpa using hW.map e
  obtain ⟨hr, w, hw, he, hf⟩ := a.geometric (e.comp j) hu
    ((C.point_comp e Y).trans (by rw [hY]; rfl))
  refine ⟨fun r h => hr r ?_, w, hw, he, fun χ => e.injective ?_⟩
  · exact (congrArg e h).trans (map_zero e)
  · rw [map_pow]
    exact hf χ

/-- No twist giving Frobenius on a lift can belong to the Weyl group
of a Levi centralized by a cocharacter noncentral in the given Levi. -/
theorem excludes (a : C.AuxiliaryValue k K L) (j : K →ₐ[k] Ω)
    (hW : IsUnit (Nat.card D.datum.weylGroup : Ω))
    {Y : ToralPoint D Ω} (hY : C.point k Y = j.comp a.value)
    (y : D.Y) (hT : ∀ r ∈ T, D.datum.root' r y = 0)
    (hy : ∃ r ∈ S, D.datum.root' r y ≠ 0)
    {v : D.X ≃ₗ[ℤ] D.X} (hv : ∀ χ, Y χ ^ Nat.card K = weylPoint v Y χ) :
    v ∉ leviWeyl D T :=
  (a.fibre j hW hY).excludes hW y hT hy hv

end AuxiliaryValue
end LeviQuotientChart
end Langlands.Endoscopy.Weighted
