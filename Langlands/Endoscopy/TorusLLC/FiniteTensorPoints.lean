import Langlands.Endoscopy.TorusLLC.Basic
import Langlands.GroupScheme.Torus.SplitCoverCocycleVanishing
import Langlands.GroupTheory.SectionCocycleForms

/-! # Invariant coefficient tensors and rational points of a torus -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC.FiniteSplitting

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover
open TorusPointsTensorGalois NormalizedTwoCocycle
open scoped CategoryTheory.MonObj TensorProduct MonoidalCategory

set_option backward.isDefEq.respectTransparency false

variable (F K : Type) [Field F] [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))

/-- The coefficient tensors with diagonal action for a finite splitting field. -/
abbrev tensors : Rep.{0} (ULift.{0} ℤ) Gal(K/F) :=
  coefficientRepresentation Gal(K/F) Kˣ ⊗ latticeRepresentation F K T

/-- Actual points over the coefficient field. -/
abbrev Points := affinePoints T.toGrp (CommAlgCat.of F K)

variable (hs : IsSplitTorus (baseChanged F K T).toGrp)

/-- Split evaluation in the module used by the section pairing. -/
def tensorEquiv (h : IsSplitTorus (baseChanged F K T).toGrp) :
    tensors F K T ≃+ Additive (Points F K T) :=
  (coefficientPointEquiv F K T h).toAddEquiv

lemma tensorEquiv_action (g : Gal(K/F)) (x : tensors F K T) :
    tensorEquiv F K T hs ((tensors F K T).ρ g x) =
      Additive.ofMul (GaloisPoint.conjugate F K T.toGrp g (tensorEquiv F K T hs x).toMul) := by
  exact Rep.hom_comm_apply (tensorPointIso F K T hs).hom g x

variable [FiniteDimensional F K] [IsGalois F K] [IsAffine T.X.left]

/-- An invariant tensor evaluated as a rational point. -/
def fixedPoint (h : IsSplitTorus (baseChanged F K T).toGrp) :
    (tensors F K T).ρ.invariants →+ Additive (TorusPoints F T) where
  toFun x := Additive.ofMul ((GaloisPoint.fixedEquiv F K T.toGrp).symm
    ⟨(tensorEquiv F K T h x.val).toMul, fun g => by
      apply Additive.ofMul.injective
      rw [← tensorEquiv_action, x.property g]
      rfl⟩)
  map_zero' := by
    change Additive.ofMul _ = Additive.ofMul (1 : TorusPoints F T)
    apply congrArg Additive.ofMul
    apply (GaloisPoint.extend_injective F K T.toGrp)
    rw [GaloisPoint.extend_fixedEquiv_symm, map_one]
    exact congrArg Additive.toMul (map_zero (tensorEquiv F K T h))
  map_add' x y := by
    apply Additive.toMul.injective
    apply (GaloisPoint.extend_injective F K T.toGrp)
    simp only [toMul_ofMul, toMul_add, map_mul, GaloisPoint.extend_fixedEquiv_symm,
      Submodule.coe_add, map_add]

lemma extend_fixedPoint (x : (tensors F K T).ρ.invariants) :
    GaloisPoint.extend F K T.toGrp (fixedPoint F K T hs x).toMul =
      (tensorEquiv F K T hs x.val).toMul :=
  GaloisPoint.extend_fixedEquiv_symm F K T.toGrp _

lemma fixedPoint_bijective : Function.Bijective (fixedPoint F K T hs) := by
  constructor
  · intro x y e
    apply Subtype.ext
    apply (tensorEquiv F K T hs).injective
    apply Additive.toMul.injective
    rw [← extend_fixedPoint, ← extend_fixedPoint, e]
  · intro t
    let x := (tensorEquiv F K T hs).symm (Additive.ofMul (GaloisPoint.extend F K T.toGrp t.toMul))
    have hx : tensorEquiv F K T hs x = Additive.ofMul (GaloisPoint.extend F K T.toGrp t.toMul) :=
      (tensorEquiv F K T hs).apply_symm_apply _
    have hi : x ∈ (tensors F K T).ρ.invariants := by
      intro g
      apply (tensorEquiv F K T hs).injective
      rw [tensorEquiv_action, hx, toMul_ofMul, GaloisPoint.conjugate_extend]
    refine ⟨⟨x, hi⟩, ?_⟩
    apply Additive.toMul.injective
    apply GaloisPoint.extend_injective F K T.toGrp
    rw [extend_fixedPoint]
    exact congrArg Additive.toMul hx

/-- The additive identification of invariant tensors with rational points. -/
def fixedPointEquiv (h : IsSplitTorus (baseChanged F K T).toGrp) :
    (tensors F K T).ρ.invariants ≃+ Additive (TorusPoints F T) :=
  AddEquiv.ofBijective _ (fixedPoint_bijective F K T h)

/-- Tensor norms correspond to the product of the conjugates of a point. -/
lemma fixedPoint_norm (x : tensors F K T) :
    (fixedPoint F K T hs (Tate.normToInvariants (tensors F K T) x)).toMul =
      GaloisPoint.norm F K T (tensorEquiv F K T hs x).toMul := by
  apply GaloisPoint.extend_injective F K T.toGrp
  rw [extend_fixedPoint, GaloisPoint.extend_norm]
  change (tensorEquiv F K T hs ((tensors F K T).ρ.norm x)).toMul = _
  rw [Representation.norm, LinearMap.sum_apply, map_sum, toMul_sum]
  exact Finset.prod_congr rfl fun g _ => congrArg Additive.toMul (tensorEquiv_action F K T hs g x)

end Langlands.Endoscopy.TorusLLC.FiniteSplitting
