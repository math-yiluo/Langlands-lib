import Langlands.Endoscopy.TwistedTransferFactor.NormTransport
import Langlands.GroupScheme.IdentityComponentRationalGalois
import Mathlib.Tactic.Group

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor
open Langlands.GroupScheme SimultaneousTransfer

universe u
variable {K : Type u} [Field K] {G H : GroupScheme (Spec (CommRingCat.of K))}
  {θ : G ≅ G} {β : H ≅ H}

private theorem change_origin {g : MulAut (rationalPoints G)}
    (hg : Function.Commute g (rationalPoints.mapEquiv θ))
    (x a b e f z : rationalPoints G) (ha : g a = x⁻¹ * b * x)
    (he : g e = (rationalTwist θ).conj x f) :
    g ((rationalTwist θ).conj z (a * e)) = (rationalTwist θ).conj (x * g z) (b * f) := by
  rw [TwistedSpace.conj_mul]
  change g (z⁻¹ * (a * e) * rationalPoints.mapEquiv θ z) =
    (g z)⁻¹ * (x⁻¹ * (b * f) * rationalPoints.mapEquiv θ x) * rationalPoints.mapEquiv θ (g z)
  change g e = x⁻¹ * f * rationalPoints.mapEquiv θ x at he
  rw [map_mul, map_mul, map_inv, map_mul, he, ha, hg z]
  group

private theorem reparam {A B : Type*} [Group A] [Group B] (s : A ≃* B) (u v : B) :
    ∃ t, s t * u = v := ⟨s.symm (v * u⁻¹), by rw [s.apply_symm_apply, inv_mul_cancel_right]⟩

private theorem reparam_left {A : Type*} [Group A] (g : MulAut A) (x z : A) :
    ∃ w, x * g w = z := ⟨g.symm (x⁻¹ * z), by rw [g.apply_symm_apply, mul_inv_cancel_left]⟩

/-- Transport of the relation in the two directions, including a paired origin shift. -/
theorem CarriesDiagram.classImage_eq [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {N M : NormChart θ β} {g : MulAut (rationalPoints G)} {h : MulAut (rationalPoints H)}
    (d : CarriesDiagram N M g h) (hg : Function.Commute g (rationalPoints.mapEquiv θ))
    (hh : Function.Commute h (rationalPoints.mapEquiv β)) (γH : rationalPoints H) :
    g '' classImage N γH = classImage M (h γH) := by
  obtain ⟨s, r, x, y, u, hs, hi, hj, he, he'⟩ := d
  have hG (t z) : g ((rationalTwist θ).conj z (N.sourceT t * N.e)) =
      (rationalTwist θ).conj (x * g z) (M.sourceT (s t * u) * M.e) := by
    rw [change_origin hg x _ _ _ _ z (hi t) he, map_mul, mul_assoc]
  have hH (t w) : h ((rationalTwist β).conj w (N.targetT (N.ξPoints t) * N.e')) =
      (rationalTwist β).conj (y * h w) (M.targetT (M.ξPoints (s t * u)) * M.e') := by
    rw [change_origin hh y _ _ _ _ w (hj _) he', hs, map_mul, map_mul, mul_assoc]
  ext p
  constructor
  · rintro ⟨q, ⟨t, z, w, hz, hw⟩, rfl⟩
    exact ⟨s t * u, x * g z, y * h w, by rw [← hG, hz], by rw [← hH, hw]⟩
  · rintro ⟨v, z', w', hz, hw⟩
    obtain ⟨t, rfl⟩ := reparam s u v
    obtain ⟨z, rfl⟩ := reparam_left g x z'
    obtain ⟨w, rfl⟩ := reparam_left h y w'
    exact ⟨_, ⟨t, z, w, rfl, h.injective ((hH t w).trans hw)⟩, (hG t z).trans hz⟩

theorem normTransport : NormTransportStatement.{u} := by
  constructor
  · intro K _ G H _ _ θ β N M g h hg hh d
    exact d.classImage_eq hg hh
  intro F _ G H _ _ θ β N σ g h d
  exact d.classImage_eq (GaloisPointComparison.rationalConjugate_naturality F _ θ.hom σ)
    (GaloisPointComparison.rationalConjugate_naturality F _ β.hom σ)

end Langlands.Endoscopy.TwistedTransferFactor
