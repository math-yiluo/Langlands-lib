import Langlands.Stabilization.Geometric.Descent.SL2Pair.Jordan
import Langlands.Stabilization.Geometric.Descent.Components
import Langlands.Endoscopy.EllipticSL2.Scheme

/-! # The quarter-turn centralizer and the transvection in its second factor -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped MatrixGroups CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.SpecialLinear.BinaryRoot
open Langlands.Endoscopy.EllipticSL2

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent.SL2Pair

section Coordinates

variable (R : Type u) [CommRing R]

/-- The element with coordinates `(0,1)` in the kernel of the quadratic norm. -/
def imaginaryUnit : Torus (-1 : R) := by
  let z : Extension (-1 : R) := ⟨0, 1⟩
  have hn : z.norm = 1 := by simp [z, QuadraticAlgebra.norm_def]
  let w : (Extension (-1 : R))ˣ :=
    (QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hn.symm ▸ isUnit_one)).unit
  refine ⟨w, MonoidHom.mem_ker.mpr (Units.ext ?_)⟩
  change Algebra.norm R z = 1
  exact (norm_eq z).trans hn

@[simp] theorem imaginaryUnit_im : (imaginaryUnit R).val.val.im = 1 := rfl

theorem embed_imaginaryUnit : embed (-1 : R) (imaginaryUnit R) = rotation R := by
  apply Subtype.ext
  rw [embed_val, matrix_apply]
  change !![(0 : R), 1; -1 * 1, 0] = !![0, 1; -1, 0]
  rw [mul_one]

theorem c_eq_rationalSection :
    c R = (productPointsEquiv (factor R) (factor R) (𝟙_ _)).symm
      (rationalSection (-1 : R) (imaginaryUnit R), 1) := by
  apply (coordinates R).injective
  rw [c, MulEquiv.apply_symm_apply]
  rw [coordinates, MulEquiv.trans_apply]
  erw [MulEquiv.apply_symm_apply]
  apply Prod.ext
  · exact ((rationalMatrixEquiv_rationalSection (-1 : R) (imaginaryUnit R)).trans
      (embed_imaginaryUnit R)).symm
  · exact (map_one (rationalMatrixEquiv R)).symm

/-- The norm kernel in the first coordinate, with the full second factor. -/
abbrev model := (schemeTorus (-1 : R)).toGrp ⊗ factor R

/-- Embedding in the ambient product. -/
def modelι : model R ⟶ group R := schemeEmbed (-1 : R) ⊗ₘ 𝟙 (factor R)

/-- The transvection viewed in the centralizer model. -/
def modelShear : rationalPoints (model R) :=
  (productPointsEquiv _ _ _).symm (1, (rationalMatrixEquiv R).symm (shear R))

open CategoryTheory.CartesianMonoidalCategory in
theorem modelι_shear : rationalPoints.map (modelι R) (modelShear R) = u R := by
  let T := (schemeTorus (-1 : R)).toGrp
  let G := factor R
  have hp (v : rationalPoints (model R)) :
      productPointsEquiv G G _ (rationalPoints.map (modelι R) v) =
        ((productPointsEquiv T G _ v).1 ≫ (schemeEmbed (-1 : R)).hom.hom,
          (productPointsEquiv T G _ v).2) := by
    change productPointsEquiv G G _ (v ≫ ((schemeEmbed (-1 : R)).hom.hom ⊗ₘ 𝟙 G.X)) = _
    apply Prod.ext <;> simp only [productPointsEquiv_fst, productPointsEquiv_snd,
      Category.assoc, tensorHom_fst, tensorHom_snd]
    · rfl
    · erw [Category.comp_id]
  apply (coordinates R).injective
  rw [u, MulEquiv.apply_symm_apply, coordinates, MulEquiv.trans_apply]
  rw [hp, modelShear, MulEquiv.apply_symm_apply, MonObj.one_comp]
  exact Prod.ext (map_one (rationalMatrixEquiv R))
    ((rationalMatrixEquiv R).apply_symm_apply (shear R))

end Coordinates

/-- Integral centralizer coordinates over arbitrary rings, and identification
of the full, neutral and inverse-image centralizers over the rationals. -/
def CentralizerStatement : Prop :=
  (∀ (R : Type) [CommRing R] (g : SL(2, R) × SL(2, R)),
    Commute g (rotation R, 1) ↔
      ∃! w : Torus (-1 : R) × SL(2, R), (embed (-1 : R) w.1, w.2) = g) ∧
  IsConnectedReductive (group ℚ) ∧ IsConnectedReductive (model ℚ) ∧
  ((group ℚ).pointCentralizer (c ℚ)).IsRepresentedBy (modelι ℚ) ∧
  (∀ m : (Gm (Spec (CommRingCat.of ℚ))).toGrp ⟶ model ℚ, IsCentral m → m = 0) ∧
  ∀ h : IsConnectedReductive (group ℚ),
    let C := (fullCentralizer h (c ℚ)).group
    IsConnectedReductive C ∧
    (∃ e : identityComponent C ≅ model ℚ, e.hom ≫ modelι ℚ = neutralι h (c ℚ)) ∧
    (∃ e : descendant h (c ℚ) (𝟙 _) ≅ model ℚ,
      e.hom ≫ modelι ℚ = descendantι h (c ℚ) (𝟙 _)) ∧
    Nat.card (RationalComponents h (c ℚ)) = 1 ∧ Nat.card (StableComponents h (c ℚ)) = 1

end Langlands.Stabilization.Geometric.Descent.SL2Pair
