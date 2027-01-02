import Langlands.Endoscopy.Weighted.CurveOrbitCoordinates
import Langlands.Endoscopy.Weighted.GeometricTruncation

/-! # Frobenius on principal points of the geometric curve -/

noncomputable section
universe u t w
open CategoryTheory AlgebraicGeometry TopologicalSpace
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPoint
open Langlands.Ngo Langlands.Ngo.Hitchin Langlands.Ngo.FamilyDisc
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.Endoscopy.Weighted.CurveFrame
open FrameDiagram LangSubgroup LangSubgroup.IndexedOrbits

section Generic
variable {k : Type u} [Field k] (X : Over (Spec (.of k)))
  (τ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k)

theorem onCurve_cancel : (onCurve X τ).left ≫ (onCurve X τ.symm).left = 𝟙 _ := by
  have h : onCurve X τ ≫ onCurve X τ.symm = 𝟙 _ := by
    unfold onCurve
    rw [← Functor.map_comp, ← Functor.map_comp]
    change (Over.pullback X.hom).map ((algSpec (.of k)).map
      ((CommAlgCat.isoMk τ).inv ≫ (CommAlgCat.isoMk τ).hom).op) = _
    rw [Iso.inv_hom_id, op_id, (algSpec (.of k)).map_id, (Over.pullback X.hom).map_id]
  exact congrArg (fun f => f.left) h

variable [IsIntegral (geom X)] [NoetherianSpace (geom X)]

theorem generic_cancel : Change.down (onGeneric X τ) ≫ Change.down (onGeneric X τ.symm) = 𝟙 _ := by
  apply Over.OverMorphism.ext
  apply (cancel_mono ((geom X).fromSpecStalk (genericPoint (geom X)))).mp
  have hw (σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k) :
      (onGeneric X σ).left ≫ (generic X).hom = (generic X).hom ≫ (onCurve X σ).left :=
    Over.w _
  change ((onGeneric X τ).left ≫ (onGeneric X τ.symm).left) ≫ (generic X).hom =
    𝟙 _ ≫ (generic X).hom
  rw [Category.assoc, hw, ← Category.assoc, hw, Category.assoc, onCurve_cancel,
    Category.comp_id, Category.id_comp]

variable (G : GroupScheme X.left)
local notation "H₀" => familyGroup X G (GeometricPicard.test k)

theorem scalar_cancel (x : generic X ⟶ (H₀).X) :
    Change.scalar G (onGeneric X τ) (Change.scalar G (onGeneric X τ.symm) x) = x := by
  apply (baseChangePointsEquiv (family X (GeometricPicard.test k)).hom G _).injective
  rw [Change.scalar_down, Change.scalar_down, ← Category.assoc, generic_cancel, Category.id_comp]

/-- Geometric coefficient change on generic sections, inverted by the
inverse coefficient automorphism. -/
def genericAction : (generic X ⟶ (H₀).X) ≃* (generic X ⟶ (H₀).X) where
  toFun := Change.scalar G (onGeneric X τ)
  invFun := Change.scalar G (onGeneric X τ.symm)
  left_inv := scalar_cancel X τ.symm G
  right_inv := scalar_cancel X τ G
  map_mul' := map_mul _

end Generic

variable {k : Type u} [Field k] [Finite k] (X : Over (Spec (.of k)))
  [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [IsIntegral (geom X)] [NoetherianSpace (geom X)]
  (δ : ∀ x : Places X, Coordinate X x.val)
  {G : Places X → Type u} [∀ i, Group (G i)] {S : ∀ i, LangSubgroup (G i)}
  {J : Places X → Type u} [∀ i, CommGroup (J i)] {I : Places X → Type t}
  {H : CommGroupScheme X.left} [Smooth (familyGroup X H.toGrp (GeometricPicard.test k)).X.hom]

local notation "H₀" => familyGroup X H.toGrp (GeometricPicard.test k)
local notation "σ₀" => FiniteField.geometricFrobenius k (AlgebraicClosure k)

/-- The range of generic sections is already mapped onto itself before
passing to any component quotient. -/
theorem principal_preimage {R : OrbitFamily S J I} (E : R.FrameCoordinates (frames X δ) H₀)
    {a : R.center} (ha : a ∈ principal X δ E) :
    ∃ b ∈ principal X δ E, E.action (frobChange X δ) b = a := by
  change E.equiv a ∈ (rationalAdeles X δ H₀).range at ha
  obtain ⟨p, hp⟩ := ha
  obtain ⟨q, hq⟩ := (genericAction X σ₀ H.toGrp).surjective p
  let b := E.equiv.symm (rationalAdeles X δ H₀ q)
  have hb : E.equiv b = rationalAdeles X δ H₀ q := E.equiv.apply_symm_apply _
  refine ⟨b, ⟨q,hb.symm⟩, E.equiv.injective ?_⟩
  rw [E.equiv_action, hb, ← hp, ← hq]
  exact act_rational X σ₀ δ H.toGrp q

namespace OrbitCoordinates
variable {X δ} {n : Places X → ℕ} {B : ∀ x, BranchChoice X x (n x)}
  {Y : Places X → Type w} [∀ i, AddCommGroup (Y i)]
  {O : ∀ i, (S i).IndexedOrbits (J i) (I i) (Y i)} [IsAffineHom H.X.hom]
  (T : OrbitCoordinates X δ B H O)
local notation "O₀" => fun x => IndexedOrbits.cycle (O x) (n x)
local notation "R₀" => IndexedOrbits.family O₀

theorem principal_bijective (N : Subgroup (R₀).center) (hn : principal X δ T.coordinates ≤ N)
    (hf : N ⊔ (MonoidHom.id (R₀).center / T.coordinates.action (frobChange X δ)).ker = ⊤) :
    Function.Bijective (centralizer X δ T.coordinates N hn hf).principalFrob := by
  let A := centralizer X δ T.coordinates N hn hf
  have hi : Function.Injective A.frob := by
    change Function.Injective (T.coordinates.action (frobChange X δ))
    rw [T.action_eq]
    intro a b h
    exact RestrictedProduct.ext _ _ fun i => ((O₀ i).action).injective
      (congrArg (fun z : (R₀).center => z i) h)
  constructor
  · intro a b h
    exact Subtype.ext (Subtype.ext (hi (congrArg (fun x : A.Principal => x.val.val) h)))
  · intro a
    obtain ⟨b,hb,e⟩ := principal_preimage X δ T.coordinates (a := a.val.val) a.property
    exact ⟨⟨⟨b, A.principal_le hb⟩, hb⟩, Subtype.ext (Subtype.ext e)⟩

end OrbitCoordinates
end Langlands.Endoscopy.Weighted.CurveFrame
