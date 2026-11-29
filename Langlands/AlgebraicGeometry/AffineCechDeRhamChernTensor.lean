import Langlands.AlgebraicGeometry.AffineDeRhamFramePullback
import Langlands.AlgebraicGeometry.AffineCechDeRhamFirstChernH2
import Langlands.AlgebraicGeometry.Modules.BiCech.Cup

/-! # The first Chern class of a tensor product of line bundles -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.Picard.OpennessOfVersality (app_res)
open Langlands.AlgebraicGeometry.Modules.BiCech (tsec isFrameOn_tsec tsec_map tsec_smul tsec_smul_right)
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter_le_apply)
open Langlands.Scheme.Modules (tensorObj)

namespace LocalFrame

variable {X : Scheme.{u}} {L M N : LineBundle X} {U U₁ U₂ : X.Opens}

/-- The tensor of two frames, transported to a line bundle identified with
their tensor product. -/
def tensorFrame (e : LocalFrame L U) (d : LocalFrame M U) (α : tensorObj L.obj M.obj ≅ N.obj) :
    LocalFrame N U :=
  ofIsFrameOn ((isFrameOn_tsec e.isFrameOn d.isFrameOn).map_iso α)

private lemma tensorFrame_restrict (e : LocalFrame L U) (d : LocalFrame M U)
    (α : tensorObj L.obj M.obj ≅ N.obj) {W : X.Opens} (h : W ≤ U) :
    (e.tensorFrame d α).restrictFrame h = α.hom.app W (tsec (e.restrictFrame h) (d.restrictFrame h)) := by
  change N.obj.presheaf.map (homOfLE h).op (α.hom.app U (tsec e.frame d.frame)) = _
  rw [← app_res, tsec_map]

/-- The transition unit of the tensor frames is the product of the two
factor transition units. -/
lemma transition_tensorFrame (e₁ : LocalFrame L U₁) (e₂ : LocalFrame L U₂)
    (d₁ : LocalFrame M U₁) (d₂ : LocalFrame M U₂) (α : tensorObj L.obj M.obj ≅ N.obj)
    {W : X.Opens} (h₁ : W ≤ U₁) (h₂ : W ≤ U₂) :
    transition (e₁.tensorFrame d₁ α) (e₂.tensorFrame d₂ α) h₁ h₂ =
      transition e₁ e₂ h₁ h₂ * transition d₁ d₂ h₁ h₂ := by
  apply Units.ext
  apply transition_val_eq
  rw [tensorFrame_restrict, tensorFrame_restrict, Units.val_mul, ← Scheme.Modules.Hom.app_smul,
    ← smul_smul, ← tsec_smul_right, ← tsec_smul, transition_smul, transition_smul]

end LocalFrame

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (U : Scheme.AffineOpenCover.{u} X) {L M N : LineBundle X}
  (e : CoverTrivialization U L) (d : CoverTrivialization U M)

/-- Tensor the frames on every chart of the cover. -/
def CoverTrivialization.tensor (α : tensorObj L.obj M.obj ≅ N.obj) :
    CoverTrivialization U N :=
  fun i => (e i).tensorFrame (d i) α

/-- Carry every chart frame through an isomorphism of line bundles. -/
def CoverTrivialization.mapIso (α : L.obj ≅ M.obj) : CoverTrivialization U M :=
  fun i => (e i).mapIso α

/-- The constant unit frame on each member of the cover. -/
def CoverTrivialization.trivial : CoverTrivialization U (LineBundle.trivial X) :=
  fun _ => LocalFrame.ofIsFrameOn (Scheme.Modules.isFrameOn_unitSection _)

private lemma transitionUnit_trivial (τ : Fin 2 → U.I₀) :
    transitionUnit (CoverTrivialization.trivial U) τ = 1 := by
  apply Units.ext
  apply LocalFrame.transition_val_eq
  rw [Units.val_one, one_smul]
  exact (Scheme.Modules.map_unitSection (homOfLE (inter_le_apply (U := coverOpens U) τ 0))).trans
    (Scheme.Modules.map_unitSection (homOfLE (inter_le_apply (U := coverOpens U) τ 1))).symm

/-- The unit transition has zero logarithmic differential. -/
theorem firstChernCocycle_trivial :
    firstChernCocycle f U (LineBundle.trivial X) (CoverTrivialization.trivial U) = 0 := by
  apply Prod.ext
  · simp only [firstChernCocycle_fst, Prod.fst_zero]
  apply Prod.ext
  · funext τ
    rw [firstChernCocycle_snd_fst, transitionUnit_trivial]
    exact RelativeForms.dlog_one
  · simp only [firstChernCocycle_snd_snd, Prod.snd_zero]

/-- The logarithmic differentials of tensor transitions add on cochains. -/
theorem firstChernCocycle_tensor (α : tensorObj L.obj M.obj ≅ N.obj) :
    firstChernCocycle f U N (e.tensor U d α) =
      firstChernCocycle f U L e + firstChernCocycle f U M d := by
  apply Prod.ext
  · simp only [Prod.fst_add, firstChernCocycle_fst, add_zero]
  apply Prod.ext
  · funext τ
    change dlogSection f (tupleTransition (e.tensor U d α) (e.tensor U d α) τ 0 1) =
      dlogSection f (tupleTransition e e τ 0 1) + dlogSection f (tupleTransition d d τ 0 1)
    unfold tupleTransition CoverTrivialization.tensor
    rw [LocalFrame.transition_tensorFrame, dlogSection_mul]
  · simp only [Prod.snd_add, firstChernCocycle_snd_snd, add_zero]

/-- Transporting the frames through an isomorphism preserves the Chern
cocycle term by term. -/
theorem firstChernCocycle_mapIso (α : L.obj ≅ M.obj) :
    firstChernCocycle f U M (e.mapIso U α) = firstChernCocycle f U L e := by
  apply Prod.ext
  · simp only [firstChernCocycle_fst]
  apply Prod.ext
  · funext τ
    change dlogSection f (tupleTransition (e.mapIso U α) (e.mapIso U α) τ 0 1) =
      dlogSection f (tupleTransition e e τ 0 1)
    unfold tupleTransition CoverTrivialization.mapIso
    rw [LocalFrame.transition_mapIso]
  · simp only [firstChernCocycle_snd_snd]

variable [Smooth f] [IsSeparated f] [Finite U.I₀]

/-- The first Chern class is additive under tensor product and independent of
all three families of frames. -/
theorem firstChernClass_tensor (α : tensorObj L.obj M.obj ≅ N.obj)
    (b : CoverTrivialization U N) :
    firstChernClass f U N b = firstChernClass f U L e + firstChernClass f U M d := by
  rw [firstChernClass_change f U N (e.tensor U d α) b]
  unfold firstChernClass
  rw [← map_add]
  congr 1
  exact Subtype.ext (firstChernCocycle_tensor f U e d α)

/-- The first Chern class depends only on the isomorphism class of the line bundle. -/
theorem firstChernClass_mapIso (α : L.obj ≅ M.obj) :
    firstChernClass f U M d = firstChernClass f U L e := by
  rw [firstChernClass_change f U M (e.mapIso U α) d]
  unfold firstChernClass
  congr 1
  exact Subtype.ext (firstChernCocycle_mapIso f U e α)

/-- The first Chern class of a trivial line bundle vanishes. -/
theorem firstChernClass_trivial (b : CoverTrivialization U (LineBundle.trivial X)) :
    firstChernClass f U (LineBundle.trivial X) b = 0 := by
  rw [firstChernClass_change f U _ (CoverTrivialization.trivial U) b]
  change (boundariesTwo f U).mkQ _ = 0
  have h : (⟨firstChernCocycle f U (LineBundle.trivial X) (CoverTrivialization.trivial U),
    firstChernCocycle_mem_cocyclesTwo f U _ _⟩ : cocyclesTwo f U) = 0 :=
    Subtype.ext (firstChernCocycle_trivial f U)
  rw [h, map_zero]

/-- An inverse line bundle has the negative first Chern class. -/
theorem firstChernClass_inverse (α : tensorObj L.obj M.obj ≅ (LineBundle.trivial X).obj) :
    firstChernClass f U M d = -firstChernClass f U L e := by
  have h := firstChernClass_tensor f U e d α (CoverTrivialization.trivial U)
  rw [firstChernClass_trivial] at h
  exact eq_neg_of_add_eq_zero_right h.symm

end Langlands.AlgebraicGeometry.AffineCechDeRham
