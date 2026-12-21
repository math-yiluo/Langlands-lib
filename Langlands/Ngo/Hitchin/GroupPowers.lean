import Langlands.Ngo.Hitchin.FixedNorm
import Langlands.GroupScheme.ProductFactorInclusion
import Langlands.GroupScheme.ProductProperties
import Langlands.GroupScheme.SmoothProducts

/-! # Realization and geometry of finite powers in the norm presentation -/

noncomputable section
universe u v
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.Obj CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.PowerCoordinates

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} (J : CommGroupScheme S) (I : Type v) [Fintype I]

private abbrev factors : Shrink.{u} I → GroupScheme S := fun _ => J.toGrp

/-- The product group scheme indexed by a finite type of any size. -/
def power : CommGroupScheme S where
  toGrp := GroupScheme.pi (factors J I)
  comm := (isCommMonObj_iff_isMulCommutative _).2 fun T =>
    { is_comm := ⟨fun x y => (piPointsEquiv (factors J I) T).injective (by
        rw [map_mul, map_mul]
        exact mul_comm _ _)⟩ }

def powerProj (i : I) : power J I ⟶ J := Additive.ofMul (Pi.π (factors J I) (equivShrink.{u} I i))

def powerSingle (i : I) : J ⟶ power J I := by
  classical
  exact Additive.ofMul (piSingle (factors J I) (equivShrink.{u} I i))

theorem power_diag (i : I) : powerSingle J I i ≫ powerProj J I i = 𝟙 J := by
  classical
  exact congrArg Additive.ofMul (piSingle_π_self (factors J I) (equivShrink.{u} I i))

theorem power_offDiag (i j : I) (h : i ≠ j) : powerSingle J I i ≫ powerProj J I j = 0 := by
  classical
  exact congrArg Additive.ofMul (piSingle_π_of_ne (factors J I)
    (show equivShrink.{u} I j ≠ equivShrink.{u} I i from (equivShrink.{u} I).injective.ne h.symm))

theorem power_total : (∑ i, powerProj J I i ≫ powerSingle J I i) = 𝟙 (power J I) := by
  classical
  suffices h : ∀ j : I, (∑ i, powerProj J I i ≫ powerSingle J I i) ≫ powerProj J I j =
      𝟙 (power J I) ≫ powerProj J I j by
    apply Additive.toMul.injective
    apply Pi.hom_ext
    intro k
    obtain ⟨j, rfl⟩ := (equivShrink.{u} I).surjective k
    exact congrArg Additive.toMul (h j)
  intro j
  rw [Preadditive.sum_comp, Finset.sum_eq_single j]
  · rw [Category.assoc, power_diag, Category.comp_id, Category.id_comp]
  · intro i _ hi
    rw [Category.assoc, power_offDiag J I i j hi, Limits.comp_zero]
  · simp

/-- The projections and one-factor inclusions of the actual product. -/
def canonical : PowerCoordinates J (power J I) I where
  proj := powerProj J I
  single := powerSingle J I
  diag := power_diag J I
  offDiag := power_offDiag J I
  total := power_total J I

private instance smoothConnected_comp :
    (@Smooth ⊓ @GeometricallyConnected : MorphismProperty Scheme.{u}).IsStableUnderComposition where
  comp_mem f g hf hg := by
    have : Smooth f := hf.1
    have : Smooth g := hg.1
    have : GeometricallyConnected f := hf.2
    have : GeometricallyConnected g := hg.2
    exact ⟨inferInstance, GeometricallyConnected.comp f g⟩

private instance smoothConnected_id :
    (@Smooth ⊓ @GeometricallyConnected : MorphismProperty Scheme.{u}).ContainsIdentities where
  id_mem X := by
    refine ⟨inferInstance, ⟨?_⟩⟩
    intro k _ x Y a b h
    have : IsIso b := h.isIso_snd_of_isIso
    exact b.homeomorph.connectedSpace_iff.mpr inferInstance

instance power_affine [IsAffineHom J.X.hom] : IsAffineHom (power J I).X.hom :=
  prop_pi_hom @IsAffineHom (factors J I) fun _ => inferInstanceAs (IsAffineHom J.X.hom)

instance power_smooth [Smooth J.X.hom] : Smooth (power J I).X.hom :=
  smooth_pi (factors J I) fun _ => inferInstanceAs (Smooth J.X.hom)

instance power_connected [Smooth J.X.hom] [GeometricallyConnected J.X.hom] :
    GeometricallyConnected (power J I).X.hom := by
  have h : Smooth (power J I).X.hom ∧ GeometricallyConnected (power J I).X.hom :=
    prop_pi_hom (@Smooth ⊓ @GeometricallyConnected) (factors J I) fun _ =>
      ⟨inferInstanceAs (Smooth J.X.hom), inferInstanceAs (GeometricallyConnected J.X.hom)⟩
  exact h.2

variable {J I} {K W : CommGroupScheme S} (U : PowerCoordinates J K I) (V : PowerCoordinates J W I)

/-- Comparison of realizations matching the individual factors. -/
def iso : K ≅ W where
  hom := U.assemble V.single
  inv := V.assemble U.single
  hom_inv_id := U.single_ext fun i => by
    rw [← Category.assoc, single_assemble, single_assemble, Category.comp_id]
  inv_hom_id := V.single_ext fun i => by
    rw [← Category.assoc, single_assemble, single_assemble, Category.comp_id]

include U V in
/-- Geometric properties of the canonical power transfer to any group
with power coordinates. -/
theorem transfer (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (h : P W.X.hom) : P K.X.hom := by
  let e : K.X ≅ W.X :=
    { hom := (CommGroupScheme.groupHom (U.iso V).hom).hom.hom
      inv := (CommGroupScheme.groupHom (U.iso V).inv).hom.hom
      hom_inv_id := congrArg (fun g => (CommGroupScheme.groupHom g).hom.hom) (U.iso V).hom_inv_id
      inv_hom_id := congrArg (fun g => (CommGroupScheme.groupHom g).hom.hom) (U.iso V).inv_hom_id }
  have : IsIso e.hom.left := ((Over.forget S).mapIso e).isIso_hom
  have hp : IsPullback e.hom.left K.X.hom W.X.hom (𝟙 S) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id]; exact e.hom.w⟩
  exact MorphismProperty.of_isPullback hp h

include U in
theorem affine [IsAffineHom J.X.hom] : IsAffineHom K.X.hom :=
  U.transfer (canonical J I) @IsAffineHom inferInstance

include U in
theorem smooth [Smooth J.X.hom] : Smooth K.X.hom :=
  U.transfer (canonical J I) @Smooth inferInstance

include U in
theorem connected [Smooth J.X.hom] [GeometricallyConnected J.X.hom] :
    GeometricallyConnected K.X.hom :=
  U.transfer (canonical J I) @GeometricallyConnected inferInstance

end Langlands.Ngo.Hitchin.PowerCoordinates
