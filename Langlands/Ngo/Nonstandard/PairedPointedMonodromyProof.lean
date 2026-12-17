import Langlands.Ngo.Nonstandard.PairedWeylTwist
import Langlands.Ngo.Nonstandard.ToralEquivarianceProof

/-! # Weyl translations in a common frame and transport of pointed monodromy -/

set_option autoImplicit false

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard

universe u v i j y z

attribute [local instance] finite_weylGroup

variable {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) (e : A.datum.weylGroup ≃* B.datum.weylGroup)
    {R : Type u} [CommRing R] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of R)}
    {D : Type v} [Group D] {ρ : EtaleRightTorsor S D} {a : D →* A.datum.Aut} {b : D →* B.datum.Aut}
    {M : ToralTwist f ρ a} {N : ToralTwist f ρ b} (W : M.Weyl) (V : N.Weyl)
    (g : M.space.bundle ≅ N.space.bundle) (h : M.base.bundle ≅ N.base.bundle)

/-- The Cartan comparison respects translation by each constant Weyl label
in any common frame, independently of a comparison of the twisted groups. -/
theorem pairedWeylAction_point (h₂ : IsUnit (secondIndex ψ : R)) (he : IntertwinesWeyl ψ e)
    (hgh : IsPairedTwistIso ψ M N g h) {T : Over S} (s : ρ.F.obj (op T))
    (w : A.datum.weylGroup) (x : T ⟶ M.space.bundle) :
    W.action.act (W.chart s (ConstantFinite.point T w)) x ≫ g.hom =
      V.action.act (V.chart s (ConstantFinite.point T (e w))) (x ≫ g.hom) := by
  obtain ⟨t, c, ht, hc, hg, _⟩ := hgh
  have hs := (toralEquivariance ψ R h₂ t c ht hc w.val (e w).val (he w)).1
  obtain ⟨y, rfl⟩ := (M.space.chart s).surjective x
  rw [W.action_chart, hg s, hg s, V.action_chart, Category.assoc, Category.assoc,
    ← Functor.map_comp, hs, Functor.map_comp]

/-- Pointed monodromy transports by the prescribed semidirect product isomorphism
for any extension of fields. -/
theorem pairedPointedMonodromy
    (E : A.datum.weylGroup ⋊[weylAction a] D ≃* B.datum.weylGroup ⋊[weylAction b] D) :
    PairedPointedMonodromyStatement ψ e W V g h E := by
  intro h₂ he hgh hE F Ω _ _ _ r s x π hπ σ
  obtain ⟨hs, hx⟩ := hπ σ
  obtain ⟨hleft, hright⟩ := hE (π σ)
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, hright, hleft]
  refine ⟨hs, ?_⟩
  rw [← Category.assoc, hx, pairedWeylAction_point ψ e W V g h h₂ he hgh, map_inv]

end Langlands.Ngo.Nonstandard
