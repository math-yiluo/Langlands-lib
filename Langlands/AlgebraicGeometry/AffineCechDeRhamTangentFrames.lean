import Langlands.AlgebraicGeometry.AffineDeRhamFramePullback
import Langlands.AlgebraicGeometry.Picard.DualNumberDeformationPresentation

/-! # Normalization of transitions of pulled-back frames -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

set_option backward.isDefEq.respectTransparency false

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.Picard.DualNumberThickening

namespace LocalFrame

variable {X : Scheme.{u}} {L : LineBundle X} {U V W : X.Opens}

/-- Multiplying each frame by a unit multiplies the transition by the ratio of
the two restricted units. -/
lemma transition_rescale (e : LocalFrame L U) (d : LocalFrame L V)
    (a : Γ(X, U)ˣ) (b : Γ(X, V)ˣ) (hU : W ≤ U) (hV : W ≤ V) :
    transition (e.rescale a) (d.rescale b) hU hV =
      Units.map (X.presheaf.map (homOfLE hV).op).hom.toMonoidHom b *
        transition e d hU hV *
        (Units.map (X.presheaf.map (homOfLE hU).op).hom.toMonoidHom a)⁻¹ := by
  apply Units.ext
  apply transition_val_eq
  let a' := Units.map (X.presheaf.map (homOfLE hU).op).hom.toMonoidHom a
  let b' := Units.map (X.presheaf.map (homOfLE hV).op).hom.toMonoidHom b
  simp only [restrictFrame, rescale_frame, Scheme.Modules.map_smul]
  change ((b' * transition e d hU hV * a'⁻¹ : Γ(X, W)ˣ) : Γ(X, W)) •
      ((a' : Γ(X, W)) • e.restrictFrame hU) =
    (b' : Γ(X, W)) • d.restrictFrame hV
  rw [← mul_smul, ← Units.val_mul, mul_assoc, inv_mul_cancel, mul_one,
    Units.val_mul, mul_smul, transition_smul]

/-- A frame cocycle restricts to the transition unit on every smaller open. -/
lemma transition_eq_restrict_frameCocycle {ι : Type u} {T : ι → X.Opens}
    (s : ∀ i, LocalFrame L (T i)) {i j : ι} {W : X.Opens}
    (hi : W ≤ T i) (hj : W ≤ T j) :
    transition (s i) (s j) hi hj =
      Units.map (X.presheaf.map (homOfLE (le_inf hi hj)).op).hom.toMonoidHom
        (CocycleGluing.frameCocycle (fun i => (s i).frame) (fun i => (s i).isFrameOn) i j) := by
  apply Units.ext
  apply transition_val_eq
  exact ((CocycleGluing.isTransition_frameCocycle (fun i => (s i).isFrameOn)).res hi hj).symm

end LocalFrame

section Normalization

open Langlands.SchemeModule

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of k))
  {L : LineBundle (thickening f)} {V : X.Opens}

private lemma unitCoefficient_liftUnit (a : Γ(X, V)ˣ) :
    unitCoefficient f V (liftUnit f V a) = 1 := by
  change (unitKernelEquiv f V).symm (normalizeUnit f V (liftUnit f V a)) = 1
  have h : normalizeUnit f V (liftUnit f V a) = 1 := by
    apply Subtype.ext
    change liftUnit f V a * (liftUnit f V (unitReduction f V (liftUnit f V a)))⁻¹ = 1
    rw [unitReduction_liftUnit, mul_inv_cancel]
  rw [h, map_one]

/-- Normalize a frame against the given reduction trivialization by a lifted
unit from the zero section. -/
def normalizeThickenedFrame
    (e : (Scheme.Modules.pullback (closedPoint f)).obj L.obj ≅ structureModule X)
    (s : LocalFrame L (projection f ⁻¹ᵁ V)) : LocalFrame L (projection f ⁻¹ᵁ V) :=
  let r := reducedCoefficient_isUnit f V L.obj e s.frame s.isFrameOn
  s.rescale (liftUnit f V r.unit⁻¹)

lemma reducedCoefficient_normalizeThickenedFrame
    (e : (Scheme.Modules.pullback (closedPoint f)).obj L.obj ≅ structureModule X)
    (s : LocalFrame L (projection f ⁻¹ᵁ V)) :
    reducedCoefficient f V L.obj e (normalizeThickenedFrame f e s).frame = 1 := by
  let r := reducedCoefficient_isUnit f V L.obj e s.frame s.isFrameOn
  change reducedCoefficient f V L.obj e
    ((liftUnit f V r.unit⁻¹ : Γ(thickening f, projection f ⁻¹ᵁ V)) • s.frame) = 1
  rw [reducedCoefficient_smul]
  change reductionMap f V ((projection f).app V ((r.unit⁻¹ : _) : Γ(X, V))) *
    reducedCoefficient f V L.obj e s.frame = 1
  rw [reductionMap_projection_apply]
  exact (congrArg (((r.unit⁻¹ : _) : Γ(X, V)) * ·) r.unit_spec).symm.trans
    (Units.inv_mul r.unit)

lemma unitCoefficient_transition_normalizeThickenedFrame {V₁ V₂ W : X.Opens}
    (e : (Scheme.Modules.pullback (closedPoint f)).obj L.obj ≅ structureModule X)
    (s : LocalFrame L (projection f ⁻¹ᵁ V₁)) (t : LocalFrame L (projection f ⁻¹ᵁ V₂))
    (h₁ : W ≤ V₁) (h₂ : W ≤ V₂) :
    unitCoefficient f W (LocalFrame.transition
      (normalizeThickenedFrame f e s) (normalizeThickenedFrame f e t)
      ((projection f).preimage_mono h₁) ((projection f).preimage_mono h₂)) =
    unitCoefficient f W (LocalFrame.transition s t
      ((projection f).preimage_mono h₁) ((projection f).preimage_mono h₂)) := by
  unfold normalizeThickenedFrame
  rw [LocalFrame.transition_rescale]
  let b₁ := (reducedCoefficient_isUnit f V₁ L.obj e s.frame s.isFrameOn).unit⁻¹
  let b₂ := (reducedCoefficient_isUnit f V₂ L.obj e t.frame t.isFrameOn).unit⁻¹
  have he₁ := liftUnit_naturality f h₁ b₁
  have he₂ := liftUnit_naturality f h₂ b₂
  change Units.map ((thickening f).presheaf.map
      (homOfLE ((projection f).preimage_mono h₁)).op).hom.toMonoidHom (liftUnit f V₁ b₁) = _ at he₁
  change Units.map ((thickening f).presheaf.map
      (homOfLE ((projection f).preimage_mono h₂)).op).hom.toMonoidHom (liftUnit f V₂ b₂) = _ at he₂
  rw [he₁, he₂]
  simp only [map_mul, map_inv, unitCoefficient_liftUnit, inv_one, one_mul, mul_one]

end Normalization

end Langlands.AlgebraicGeometry.AffineCechDeRham
