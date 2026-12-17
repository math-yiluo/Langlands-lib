import Langlands.Ngo.Nonstandard.ToralDescent
import Langlands.Ngo.Nonstandard.ToralDilationComparisonProof

/-! # Scalar equivariance in the common outer twist -/

set_option autoImplicit false
noncomputable section

open AlgebraicGeometry CategoryTheory
open Langlands.GroupScheme Langlands.Endoscopy.Nonstandard
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Nonstandard

universe u v i j y z

variable {R : Type u} [CommRing R] {S : Scheme.{u}} {f : S ⟶ Spec (CommRingCat.of R)}

/-- The pullback adjunction transports equivariance on points to the relative actions. -/
private theorem relativeAct_map {V W : Over (Spec (CommRingCat.of R))}
    (α : SchemeAction (Gm (Spec (CommRingCat.of R))).toGrp V)
    (β : SchemeAction (Gm (Spec (CommRingCat.of R))).toGrp W) (p : V ⟶ W)
    (hp : ∀ {U : Over (Spec (CommRingCat.of R))} (r : U ⟶ (Gm (Spec (CommRingCat.of R))).X)
      (y : U ⟶ V), α.act r y ≫ p = β.act r (y ≫ p))
    {T : Over S} (s : T ⟶ (Gm S).X) (x : T ⟶ (Over.pullback f).obj V) :
    ToralTwist.relativeAct α s x ≫ (Over.pullback f).map p =
      ToralTwist.relativeAct β s (x ≫ (Over.pullback f).map p) := by
  unfold ToralTwist.relativeAct
  rw [← Adjunction.homEquiv_naturality_right, hp, Adjunction.homEquiv_naturality_right_symm]

/-- Equivariance of the split maps passes to any pair with the required frame formulas. -/
theorem toralTwistEquivariance {A : BasedDatum.{i,u,y}} {B : BasedDatum.{j,u,z}}
    (ψ : Isogeny A B) {R : Type u} [CommRing R] {S : Scheme.{u}}
    {f : S ⟶ Spec (CommRingCat.of R)} {D : Type v} [Group D] {ρ : EtaleRightTorsor S D}
    {a : D →* A.datum.Aut} {b : D →* B.datum.Aut} (M : ToralTwist f ρ a) (N : ToralTwist f ρ b) :
    ToralTwistEquivarianceStatement ψ M N := by
  rintro h₂ g h ⟨t, c, ht, hc, hg, hh⟩ δ ε L K
  constructor
  · apply (Hitchin.Dilation.ofGm_equivariant_iff _ _ _).2
    intro T r x
    apply ρ.hom_ext
    intro U k s
    rw [← Category.assoc, SchemeAction.naturality, SchemeAction.naturality, ← Category.assoc]
    obtain ⟨y, hy⟩ := (M.space.chart s).surjective (k ≫ x)
    rw [← hy, L.space_chart, hg, hg, K.space_chart,
      relativeAct_map δ.spaceAction ε.spaceAction (cartanIso A B t).hom
        (fun r => (toralDilationComparison ψ R h₂ t c ht hc δ ε r).1)]
  · apply (Hitchin.Dilation.ofGm_equivariant_iff _ _ _).2
    intro T r x
    apply ρ.hom_ext
    intro U k s
    rw [← Category.assoc, SchemeAction.naturality, SchemeAction.naturality, ← Category.assoc]
    obtain ⟨y, hy⟩ := (M.base.chart s).surjective (k ≫ x)
    rw [← hy, L.base_chart, hh, hh, K.base_chart,
      relativeAct_map δ.baseAction ε.baseAction (characteristicIso A B c).hom
        (fun r => (toralDilationComparison ψ R h₂ t c ht hc δ ε r).2)]

end Langlands.Ngo.Nonstandard
