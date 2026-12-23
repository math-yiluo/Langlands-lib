import Langlands.Endoscopy.Weighted.AuxiliaryFibre

/-! # Reduction of toral lifts of integral invariant values -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard Ngo

section Reduction

variable {D : BasedDatum} {R Ω Δ : Type*} [CommRing R]
  [Field Ω] [Algebra R Ω] [Field Δ]
  {φ : integralClosure R Ω →+* Δ} {X : ToralPoint D Ω} {Y : ToralPoint D Δ}

/-- Each character coordinate is integral and has the specified reduction. -/
def ToralPoint.Specializes (X : ToralPoint D Ω) (φ : integralClosure R Ω →+* Δ)
    (Y : ToralPoint D Δ) : Prop :=
  ∀ χ, ∃ z : integralClosure R Ω, (z : Ω) = X χ ∧ φ z = Y χ

theorem ToralPoint.Specializes.regular (h : X.Specializes φ Y) (hr : ToralRegular Y) :
    ToralRegular X := by
  intro i hi
  obtain ⟨z, hz, he⟩ := h (D.datum.root i)
  have h0 : z = 0 := Subtype.ext (hz.trans hi)
  exact hr i (he.symm.trans (by rw [h0, map_zero]))

theorem ToralPoint.Specializes.twist {F : Type*} [Field F] [Algebra F Ω] [Algebra R F]
    [IsScalarTower R F Ω] (h : X.Specializes φ Y) {σ : Gal(Ω/F)} {f : Δ → Δ}
    (hf : ∀ z : integralClosure R Ω, φ (σ • z) = f (φ z))
    {w : D.X ≃ₗ[ℤ] D.X} (hw : ∀ χ, σ (X χ) = weylPoint w X χ) :
    ∀ χ, f (Y χ) = weylPoint w Y χ := by
  intro χ
  obtain ⟨z, hz, he⟩ := h χ
  obtain ⟨t, ht, h'⟩ := h (w.symm χ)
  have heq : σ • z = t := by
    apply Subtype.ext
    change σ (z : Ω) = (t : Ω)
    rw [hz, ht, hw, weylPoint_apply]
  rw [weylPoint_apply, ← he, ← hf, heq, h']

end Reduction

namespace LeviQuotientChart

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
  {D : BasedDatum} {S : Set D.I} {C : LeviQuotientChart D S P}
  {k R Ω Δ : Type*} [Field k] [CommRing R] [Algebra k R]
  [Field Ω] [Algebra k Ω] [Algebra R Ω] [IsScalarTower k R Ω]
  [Field Δ] [Algebra k Δ]
  [Finite ι] [Module.Free ℤ U] [Module.Finite ℤ U]
  {b : toralInvariants k P →ₐ[k] R} {X : ToralPoint D Ω}

/-- If the invariant values lie in `R`, evaluation of every polynomial on the
toral lift is integral over `R`. -/
theorem lift_isIntegral (hX : C.point k X = (IsScalarTower.toAlgHom k R Ω).comp b)
    (f : toralAlgebra k U) : IsIntegral R (C.lift k X f) := by
  have : Finite P.weylGroup := Ngo.finite_weylGroup P
  have : Module.Finite (toralInvariants k P) (toralAlgebra k U) :=
    toralAlgebra_finite k U ι V P
  refine IsIntegral.map_of_comp_eq b.toRingHom (C.lift k X).toRingHom ?_
    (Algebra.IsIntegral.isIntegral (R := toralInvariants k P) f)
  exact RingHom.ext fun g => DFunLike.congr_fun hX.symm g

/-- Specialization of an integral invariant point commutes with taking
toral lifts along a chosen residue map of the integral closure. -/
theorem specialize (hX : C.point k X = (IsScalarTower.toAlgHom k R Ω).comp b)
    (r : R →ₐ[k] Δ) (φ : integralClosure R Ω →+* Δ)
    (hφ : ∀ x, φ (algebraMap R (integralClosure R Ω) x) = r x) :
    ∃ Y : ToralPoint D Δ, C.point k Y = r.comp b ∧ X.Specializes φ Y := by
  let g := (C.lift k X).toRingHom.codRestrict (integralClosure R Ω).toSubring
    (lift_isIntegral hX)
  have hg (f : toralAlgebra k U) : (g f : Ω) = C.lift k X f := rfl
  have hb (f : toralInvariants k P) :
      g f.val = algebraMap R (integralClosure R Ω) (b f) :=
    Subtype.ext (DFunLike.congr_fun hX f)
  let t : toralAlgebra k U →ₐ[k] Δ :=
    { φ.comp g with
      commutes' := by
        intro a
        change φ (g (algebraMap k (toralInvariants k P) a).val) = algebraMap k Δ a
        rw [hb, hφ, b.commutes, r.commutes] }
  refine ⟨C.vector k t, ?_, fun χ => ⟨g (toralLinear k (C.weight χ)), ?_, rfl⟩⟩
  · unfold point
    rw [lift_vector]
    apply AlgHom.ext
    intro f
    change φ (g f.val) = r (b f)
    rw [hb, hφ]
  · rw [hg, lift_linear]

end LeviQuotientChart
end Langlands.Endoscopy.Weighted
