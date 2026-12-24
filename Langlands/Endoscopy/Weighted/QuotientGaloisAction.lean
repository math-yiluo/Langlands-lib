import Langlands.Endoscopy.Weighted.ToralGaloisAction
import Langlands.Endoscopy.Weighted.AuxiliaryMonodromy
import Langlands.Endoscopy.Weighted.RationalQuotient

/-! # The character action of an equivariant point of the Levi quotient -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LeviQuotientChart
open Nonstandard Ngo

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency false

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {P : RootDatum ι U V}
    {D : BasedDatum} {S : Set D.I} {C : LeviQuotientChart D S P}
    {k F E L : Type*} [Field k] [Field F] [Field E] [Field L] [Algebra k L]
    [Algebra F L] [Algebra k F] [IsScalarTower k F L]
    {ρ : Gal(L/F) →* D.datum.Aut} {δ : Gal(L/F) →* P.Aut}
    {a : toralInvariants k P →ₐ[k] L} {X : ToralPoint D L}

/-- Equivariance of the quotient evaluation gives a Weyl correction for
one element of the Galois group. -/
theorem correction_of_equivariant [Finite ι] (hf : C.RegularFibres k L)
    (hC : C.MatchesAction ρ δ) (hr : ToralRegular X) (hx : C.point k X = a)
    (σ : Gal(L/F)) (he : (σ.restrictScalars k).toAlgHom.comp a =
      a.comp (invariantTransport k P (δ σ))) :
    ∃ w ∈ leviWeyl D S, ∀ χ, X ((w * (ρ σ).weightEquiv) χ) = σ (X χ) := by
  obtain ⟨v, hv⟩ := hC σ
  let r := v.val * (ρ σ).weightEquiv
  let s := σ.toAlgHom.toRingHom.toAddMonoidHom.toIntLinearMap
  let Y := changePoint r s X
  have ht : (C.lift k Y).comp (Ngo.toralTransport k P (δ σ)) =
      (σ.restrictScalars k).toAlgHom.comp (C.lift k X) := by
    apply toralAlgHom_ext
    intro u
    obtain ⟨χ, rfl⟩ := C.weight.surjective u
    rw [AlgHom.comp_apply, Ngo.toralTransport_linear, hv, lift_linear,
      AlgHom.comp_apply, lift_linear]
    exact congrArg (fun z => σ (X z)) (r.symm_apply_apply χ)
  have hy : C.point k Y = a := by
    apply AlgHom.ext
    intro f
    let g := invariantTransport k P (δ σ)⁻¹ f
    have hg : invariantTransport k P (δ σ) g = f := by
      change (invariantTransport k P (δ σ) * invariantTransport k P (δ σ)⁻¹) f = f
      rw [← map_mul, mul_inv_cancel, map_one]
      rfl
    rw [← hg]
    have h : C.point k Y (invariantTransport k P (δ σ) g) = σ (C.point k X g) :=
      DFunLike.congr_fun ht g.val
    rw [h, hx]
    exact DFunLike.congr_fun he g
  have hd : a (rootDiscriminant k P) ≠ 0 := by
    rw [← hx, point_discriminant]
    exact ToralPoint.leviProduct_ne_zero hr
  obtain ⟨w, hw, e⟩ := toralOrbit_eq_iff.mp ((hf a hd).2 Y X hy hx)
  refine ⟨w * v.val, mul_mem hw v.property, fun χ => ?_⟩
  rw [mul_assoc]
  have h := LinearMap.congr_fun e (w (r χ))
  change σ (X (r.symm (w.symm (w (r χ))))) = X (w (r χ)) at h
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at h
  exact h.symm

namespace EllipticMonodromy
variable [Algebra E L] (ha : C.EllipticMonodromy E L a) (hx : C.point k X = a)

include ha hx in
theorem regular : ToralRegular X := by
  obtain ⟨σ, hσ⟩ := ha.2
  exact (hσ X hx).1

variable [Finite ι] [Module.Free ℤ U] [Module.Finite ℤ U] [IsSepClosed L]

/-- The representation attached to any lift of an equivariant quotient point
with elliptic monodromy over `E`. -/
def galoisAction (hW : IsUnit (Nat.card D.datum.weylGroup : L))
    (hC : C.MatchesAction ρ δ) (hs : ∀ σ, (ρ σ).indexEquiv '' S = S)
    (he : ∀ σ : Gal(L/F), (σ.restrictScalars k).toAlgHom.comp a =
      a.comp (invariantTransport k P (δ σ))) : ToralGaloisAction ρ S X :=
  ToralGaloisAction.ofCorrections hs (fun σ => correction_of_equivariant
    (C.regularFibres_of_unit k hW) hC (ha.regular hx) hx σ (he σ)) (ha.regular hx) hW

variable [Algebra F E] [IsScalarTower F E L]

include ha hx in
omit [Finite ι] [Module.Free ℤ U] [Module.Finite ℤ U] [IsSepClosed L]
    [Algebra k F] [IsScalarTower k F L] in
theorem elliptic_element (A : ToralGaloisAction ρ S X)
    (hW : IsUnit (Nat.card D.datum.weylGroup : L))
    (hρ : ∀ σ : Gal(L/E), ρ (σ.restrictScalars F) = 1) :
    ∃ σ : Gal(L/E), A.action (σ.restrictScalars F) ∈ leviWeyl D S ∧
      IsLeviElliptic S (A.action (σ.restrictScalars F)) := by
  obtain ⟨σ, hσ⟩ := ha.2
  exact ⟨σ⁻¹, A.elliptic_of_twist hW (hρ σ) (hσ X hx)⟩

end EllipticMonodromy
end Langlands.Endoscopy.Weighted.LeviQuotientChart
