import Langlands.GroupScheme.ClosedImmersionPointLift
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.GeneralLinearPointTopology
import Langlands.GroupScheme.Rational.Characters
import Langlands.AlgebraicGeometry.PointTopology.RationalPoints

/-! # Lifting matrices into a closed subgroup through specializations -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.GroupScheme.JordanComponents

open Langlands.AlgebraicGeometry.PointTopology

variable {k : Type u} [Field k] {Z : GroupScheme (Spec (CommRingCat.of k))}
  {n : Type} [Fintype n] [DecidableEq n]

/-- The matrix of a rational point agrees with the matrix of the corresponding affine point
with values in `k`. -/
theorem rationalMatrix_eq_affineMatrix (ρ : MatrixRepresentation Z n) (g : rationalPoints Z) :
    ρ.rationalMatrix g = ρ.affineMatrix (CommAlgCat.of k k) (rationalPointEquiv k Z.X g) := by
  apply Units.ext
  ext i j
  rw [MatrixRepresentation.rationalMatrix_apply_apply, MatrixRepresentation.affineMatrix_apply,
    GeneralLinear.affinePointsEquiv_entry_evaluation]
  change (Scheme.ΓSpecIso (CommRingCat.of k)).hom
      ((g.left ≫ ρ.hom.hom.left).appTop _) =
    (Scheme.ΓSpecIso (CommRingCat.of k)).hom
      (((rationalPointEquiv k Z.X g).left ≫ ρ.hom.hom.left).appTop _)
  rw [rationalPointEquiv_left]
  rfl

/-- Restricting a representation along a homomorphism `f` computes matrices of rational points
through `f`. -/
theorem rationalMatrix_restrict {H : GroupScheme (Spec (CommRingCat.of k))}
    (ρ : MatrixRepresentation Z n) (f : H ⟶ Z) (x : rationalPoints H) :
    (ρ.restrict f).rationalMatrix x = ρ.rationalMatrix (x ≫ f.hom.hom) := by
  rw [rationalMatrix_eq_affineMatrix, rationalMatrix_eq_affineMatrix,
    MatrixRepresentation.affineMatrix_restrict, rationalPointEquiv_natural]

/-- A closed embedding restricted to a closed subgroup is a closed embedding. -/
theorem isClosedSubgroup_restrict {H : GroupScheme (Spec (CommRingCat.of k))}
    (ρ : MatrixRepresentation Z n) (hρ : IsClosedSubgroup ρ) (f : H ⟶ Z)
    (hf : IsClosedSubgroup f) : IsClosedSubgroup (ρ.restrict f) := by
  let : IsClosedImmersion ρ.hom.hom.left := hρ
  let : IsClosedImmersion f.hom.hom.left := hf
  change IsClosedImmersion (f.hom.hom.left ≫ ρ.hom.hom.left)
  infer_instance

/-- The rational point obtained by specializing an affine point along a `k`-algebra map
`f : B →ₐ[k] k`. -/
def specialize {B : Type u} [CommRing B] [Algebra k B] (f : B →ₐ[k] k)
    (y : Z.affinePoints (CommAlgCat.of k B)) : rationalPoints Z :=
  (rationalPointEquiv k Z.X).symm (Z.affinePointMap (CommAlgCat.ofHom f) y)

/-- The matrix of a specialized point is the specialized matrix. -/
theorem rationalMatrix_specialize (ρ : MatrixRepresentation Z n) {B : Type u} [CommRing B]
    [Algebra k B] (f : B →ₐ[k] k) (y : Z.affinePoints (CommAlgCat.of k B)) :
    (ρ.rationalMatrix (specialize f y) : Matrix n n k) =
      f.mapMatrix (ρ.affineMatrix (CommAlgCat.of k B) y : Matrix n n B) := by
  rw [specialize, rationalMatrix_eq_affineMatrix, Equiv.apply_symm_apply,
    MatrixRepresentation.affineMatrix_apply, MatrixRepresentation.affineMatrix_apply,
    Z.affinePointMap_apply, Category.assoc, GeneralLinear.affinePointsEquiv_naturality]
  rfl

/-- **Lifting through specializations.** Let `ζ` be a closed embedding of an affine group `Z`
into `GL_n` and `Φ ∈ GL_n(B)` for a `k`-algebra `B`. If a family of `k`-algebra maps
`B → k` detects zero, and every specialization of `Φ` along the family is the matrix of a
rational point of `Z`, then `Φ` is the matrix of a `B`-point of `Z`. -/
theorem exists_affinePoint_of_specializations [IsAffine Z.X.left]
    (ζ : MatrixRepresentation Z n) (hζ : IsClosedSubgroup ζ)
    (B : Type u) [CommRing B] [Algebra k B] {J : Type*} (e : J → (B →ₐ[k] k))
    (he : ∀ b : B, (∀ i, e i b = 0) → b = 0) (Φ : GL n B)
    (hΦ : ∀ i, ∃ x : rationalPoints Z,
      (ζ.rationalMatrix x : Matrix n n k) = (e i).mapMatrix (Φ : Matrix n n B)) :
    ∃ y : Z.affinePoints (CommAlgCat.of k B), ζ.affineMatrix (CommAlgCat.of k B) y = Φ := by
  let G := GeneralLinear.groupScheme n (CommRingCat.of k)
  let gl := GeneralLinear.affinePointsEquiv n (CommRingCat.of k)
  let z : G.affinePoints (CommAlgCat.of k B) := (gl (CommAlgCat.of k B)).symm Φ
  have hz : gl (CommAlgCat.of k B) z = Φ := (gl (CommAlgCat.of k B)).apply_symm_apply Φ
  have hspec (i : J) : ∃ x : Z.affinePoints (CommAlgCat.of k k),
      G.affinePointMap (CommAlgCat.ofHom (e i)) z = x ≫ ζ.hom.hom := by
    obtain ⟨x, hx⟩ := hΦ i
    refine ⟨rationalPointEquiv k Z.X x, ?_⟩
    apply (gl (CommAlgCat.of k k)).injective
    apply Units.ext
    rw [G.affinePointMap_apply, GeneralLinear.affinePointsEquiv_naturality]
    change (e i).mapMatrix ((gl (CommAlgCat.of k B) z : GL n B) : Matrix n n B) =
      ((ζ.affineMatrix (CommAlgCat.of k k) (rationalPointEquiv k Z.X x) : GL n k) :
        Matrix n n k)
    rw [← rationalMatrix_eq_affineMatrix, hx, hz]
  have hkernel (a : Γ(G.X.left, ⊤)) (ha : ζ.hom.hom.left.appTop a = 0) :
      G.affinePointEvaluation (CommAlgCat.of k B) z a = 0 := by
    apply he
    intro i
    obtain ⟨x, hx⟩ := hspec i
    change CommAlgCat.ofHom (e i) (G.affinePointEvaluation (CommAlgCat.of k B) z a) = 0
    rw [← G.affinePointEvaluation_map, hx, GroupScheme.affinePointEvaluation_postcomp, ha,
      map_zero]
  let : IsClosedImmersion ζ.hom.hom.left := hζ
  let : IsAffine G.X.left := GeneralLinear.isAffine_groupScheme n (CommRingCat.of k)
  obtain ⟨y, hy⟩ := exists_comp_eq_of_evaluation_eq_zero ζ B z hkernel
  refine ⟨y, ?_⟩
  rw [MatrixRepresentation.affineMatrix_apply, hy]
  exact hz

end Langlands.GroupScheme.JordanComponents
