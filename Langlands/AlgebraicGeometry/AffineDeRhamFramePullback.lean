import Langlands.AlgebraicGeometry.AffineCechDeRhamFirstChern
import Langlands.AlgebraicGeometry.Picard.OpennessOfVersality.FrameCoord

/-! # Pullback and rescaling of line-bundle frames -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.AffineCechDeRham.LocalFrame

open Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.Picard.OpennessOfVersality (app_res res_res)
open Scheme.Modules (IsFrameOn pullbackLocalSection)

variable {X Z : Scheme.{u}} {L M : LineBundle X} {U U₁ U₂ : X.Opens}

/-- A frame gives the sheaf-theoretic frame condition on its open. -/
lemma isFrameOn (e : LocalFrame L U) : IsFrameOn e.frame U :=
  fun W h _ => e.bijective W h

/-- Regard a section satisfying the frame condition on its open as a local frame. -/
def ofIsFrameOn {s : Γ(L.obj, U)} (hs : IsFrameOn s U) : LocalFrame L U :=
  ⟨s, fun _ h => hs.bijective h h⟩

/-- The frame section determines the local frame. -/
lemma frame_injective : Function.Injective (frame : LocalFrame L U → Γ(L.obj, U)) := by
  rintro ⟨s, hs⟩ ⟨s', hs'⟩ h
  change s = s' at h
  subst s'
  rfl

@[simp]
lemma restrictFrame_self (e : LocalFrame L U) : e.restrictFrame (le_rfl : U ≤ U) = e.frame := by
  exact ConcreteCategory.congr_hom (L.obj.presheaf.map_id (op U)) e.frame

/-- Multiply a local frame by a unit of its section ring. -/
def rescale (e : LocalFrame L U) (a : Γ(X, U)ˣ) : LocalFrame L U :=
  ofIsFrameOn (DualNumberThickening.isFrameOn_smul_unit e.frame e.isFrameOn a)

@[simp]
lemma rescale_frame (e : LocalFrame L U) (a : Γ(X, U)ˣ) :
    (e.rescale a).frame = (a : Γ(X, U)) • e.frame := rfl

/-- Pull back a local frame and restrict to a subopen of the inverse image. -/
def pullbackOn (k : Z ⟶ X) (e : LocalFrame L U) {W : Z.Opens} (h : W ≤ k ⁻¹ᵁ U) :
    LocalFrame ((LineBundle.pullback k).obj L) W :=
  ofIsFrameOn (((e.isFrameOn.pullbackLocalSection k).map (homOfLE h)).mono h)

@[simp]
lemma pullbackOn_frame (k : Z ⟶ X) (e : LocalFrame L U) {W : Z.Opens} (h : W ≤ k ⁻¹ᵁ U) :
    (e.pullbackOn k h).frame =
      ((Scheme.Modules.pullback k).obj L.obj).presheaf.map (homOfLE h).op
        (pullbackLocalSection k e.frame) := rfl

/-- Carry a frame through an isomorphism of the underlying line-bundle sheaves. -/
def mapIso (e : LocalFrame L U) (α : L.obj ≅ M.obj) : LocalFrame M U :=
  ofIsFrameOn (e.isFrameOn.map_iso α)

@[simp]
lemma mapIso_restrictFrame (e : LocalFrame L U) (α : L.obj ≅ M.obj)
    {W : X.Opens} (h : W ≤ U) :
    (e.mapIso α).restrictFrame h = α.hom.app W (e.restrictFrame h) :=
  (app_res α.hom h e.frame).symm

/-- An isomorphism of line bundles preserves the transition between the
images of two frames. -/
lemma transition_mapIso (e₁ : LocalFrame L U₁) (e₂ : LocalFrame L U₂) (α : L.obj ≅ M.obj)
    {W : X.Opens} (h₁ : W ≤ U₁) (h₂ : W ≤ U₂) :
    transition (e₁.mapIso α) (e₂.mapIso α) h₁ h₂ = transition e₁ e₂ h₁ h₂ := by
  apply Units.ext
  apply transition_val_eq
  rw [mapIso_restrictFrame, mapIso_restrictFrame, ← Scheme.Modules.Hom.app_smul, transition_smul]

private lemma pullbackOn_restrictFrame (k : Z ⟶ X) (e : LocalFrame L U)
    {V : X.Opens} (hV : V ≤ U) {W W' : Z.Opens}
    (hW : W ≤ k ⁻¹ᵁ U) (hW' : W' ≤ W) (h : W' ≤ k ⁻¹ᵁ V) :
    (e.pullbackOn k hW).restrictFrame hW' =
      ((Scheme.Modules.pullback k).obj L.obj).presheaf.map (homOfLE h).op
        (pullbackLocalSection k (e.restrictFrame hV)) := by
  rw [restrictFrame, pullbackOn_frame, ← Scheme.Modules.map_homOfLE_pullbackLocalSection k hV]
  exact (res_res ((Scheme.Modules.pullback k).obj L.obj) hW hW' _).trans
    (res_res ((Scheme.Modules.pullback k).obj L.obj) (k.preimage_mono hV) h _).symm

/-- On a common subopen the transition of pulled-back frames is the
pullback of the original transition unit. -/
lemma transition_pullbackOn (k : Z ⟶ X) (e₁ : LocalFrame L U₁) (e₂ : LocalFrame L U₂)
    {V : X.Opens} (h₁ : V ≤ U₁) (h₂ : V ≤ U₂)
    {W₁ W₂ W : Z.Opens} (a₁ : W₁ ≤ k ⁻¹ᵁ U₁) (a₂ : W₂ ≤ k ⁻¹ᵁ U₂)
    (b₁ : W ≤ W₁) (b₂ : W ≤ W₂) (h : W ≤ k ⁻¹ᵁ V) :
    transition (e₁.pullbackOn k a₁) (e₂.pullbackOn k a₂) b₁ b₂ =
      Units.map (k.appLE V W h).hom.toMonoidHom (transition e₁ e₂ h₁ h₂) := by
  apply Units.ext
  apply transition_val_eq
  rw [pullbackOn_restrictFrame k e₁ h₁ a₁ b₁ h, pullbackOn_restrictFrame k e₂ h₂ a₂ b₂ h,
    ← transition_smul e₁ e₂ h₁ h₂, Scheme.Modules.pullbackLocalSection_smul, Scheme.Modules.map_smul]
  rfl

/-- When units of the chart lift, any prescribed frame on the pulled-back
chart is the pullback of a rescaling of the original frame. -/
lemma exists_rescale_pullbackOn_eq (k : Z ⟶ X) (e : LocalFrame L U)
    {W : Z.Opens} (h : W ≤ k ⁻¹ᵁ U)
    (hunit : Function.Surjective (Units.map (k.appLE U W h).hom.toMonoidHom))
    (e' : LocalFrame ((LineBundle.pullback k).obj L) W) :
    ∃ a : Γ(X, U)ˣ, (e.rescale a).pullbackOn k h = e' := by
  let b := transition (e.pullbackOn k h) e' le_rfl le_rfl
  obtain ⟨a, ha⟩ := hunit b
  refine ⟨a, frame_injective ?_⟩
  have htrans := transition_smul (e.pullbackOn k h) e' (le_rfl : W ≤ W) le_rfl
  change (b : Γ(Z, W)) • _ = _ at htrans
  simp only [restrictFrame_self] at htrans
  rw [pullbackOn_frame, rescale_frame, Scheme.Modules.pullbackLocalSection_smul, Scheme.Modules.map_smul]
  change ((Units.map (k.appLE U W h).hom.toMonoidHom a : Γ(Z, W)ˣ) : Γ(Z, W)) •
    (e.pullbackOn k h).frame = e'.frame
  rwa [ha]

end Langlands.AlgebraicGeometry.AffineCechDeRham.LocalFrame
