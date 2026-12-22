import Langlands.Stabilization.Elliptic.SL2.StrongIndex
import Langlands.Stabilization.Elliptic.SL2.DualProof
import Langlands.Stabilization.Elliptic.SL2.DeterminantProof
import Langlands.Endoscopy.TransferFactor.SimplyConnectedInvariant
import Langlands.Endoscopy.EllipticSL2.ConjugacyProof
import Langlands.GroupScheme.SpecialLinearSimplyConnected
import Langlands.GroupScheme.SpecialLinearTorus
import Langlands.GroupScheme.SpecialLinearBinaryRootClosed
import Langlands.GroupScheme.CorepresentedAffineComparison
import Langlands.GroupScheme.CorepresentedPoints
import Langlands.GroupScheme.RepresentedSubgroupTransport
import Langlands.GroupScheme.Absolute.ParabolicTransport
import Langlands.GroupScheme.Absolute.CocharacterAveraging
import Langlands.GroupScheme.Rational.VectorGroupUnipotent
import Langlands.GroupScheme.Rational.CharacterBaseChange
import Langlands.GroupScheme.Torus.UnipotentHomNonsplit
import Langlands.GroupScheme.Torus.SplitLatticeBaseChange

/-! # Conjugation, centralizers and the derived cover of SL₂ -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.SL2

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry Opposite
open _root_.CategoryTheory.CartesianMonoidalCategory _root_.CategoryTheory.MonoidalCategory
open GroupScheme GroupScheme.AlgebraicFundamentalGroup Endoscopy.EllipticSL2
open scoped CategoryTheory.MonObj MatrixGroups

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-! ### Conjugation by invertible matrices -/

section Conjugation

variable {A : Type*} [CommRing A]

/-- Conjugation `x ↦ g x g⁻¹` by an invertible matrix on determinant-one matrices. -/
def matrixConj (g : GL (Fin 2) A) : SL(2, A) →* SL(2, A) where
  toFun x := ⟨(g : Matrix (Fin 2) (Fin 2) A) * x * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) A), by
    rw [Matrix.det_mul, Matrix.det_mul, x.prop, mul_one, ← Matrix.det_mul, Units.mul_inv,
      Matrix.det_one]⟩
  map_one' := Subtype.ext (by
    change (g : Matrix (Fin 2) (Fin 2) A) * 1 * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) A) = 1
    rw [Matrix.mul_one, Units.mul_inv])
  map_mul' x y := Subtype.ext (by
    change (g : Matrix (Fin 2) (Fin 2) A) * ((x : Matrix (Fin 2) (Fin 2) A) * y) *
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) A) =
      ((g : Matrix (Fin 2) (Fin 2) A) * x * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) A)) *
        ((g : Matrix (Fin 2) (Fin 2) A) * y * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) A))
    have h : (↑g⁻¹ : Matrix (Fin 2) (Fin 2) A) * (g : Matrix (Fin 2) (Fin 2) A) = 1 :=
      Units.inv_mul g
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (↑g⁻¹ : Matrix (Fin 2) (Fin 2) A), h, Matrix.one_mul])

@[simp] theorem coe_matrixConj (g : GL (Fin 2) A) (x : SL(2, A)) :
    ((matrixConj g x : SL(2, A)) : Matrix (Fin 2) (Fin 2) A) =
      (g : Matrix (Fin 2) (Fin 2) A) * x * (↑g⁻¹ : Matrix (Fin 2) (Fin 2) A) :=
  rfl

variable (R : CommRingCat.{0})

/-- Conjugation by an invertible matrix over the base, natural in the test algebra. -/
def conjTrans (g : GL (Fin 2) R) :
    SpecialLinear.functor (Fin 2) R ⟶ SpecialLinear.functor (Fin 2) R where
  app B := GrpCat.ofHom (matrixConj (Matrix.GeneralLinearGroup.map (algebraMap R B) g))
  naturality B C f := by
    apply GrpCat.hom_ext
    apply MonoidHom.ext
    intro x
    apply Subtype.ext
    change ((g : Matrix (Fin 2) (Fin 2) R).map (algebraMap R C) *
        (show SL(2, B) from x).val.map f.hom.toRingHom *
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R).map (algebraMap R C)) =
      ((g : Matrix (Fin 2) (Fin 2) R).map (algebraMap R B) * (show SL(2, B) from x).val *
        (↑g⁻¹ : Matrix (Fin 2) (Fin 2) R).map (algebraMap R B)).map f.hom.toRingHom
    rw [Matrix.map_mul, Matrix.map_mul, Matrix.map_map, Matrix.map_map]
    congr 3 <;> ext r <;> simp

/-- Conjugation by an invertible matrix, as an endomorphism of the group scheme `SL₂`. -/
def conjMap (g : GL (Fin 2) R) :
    SpecialLinear.groupScheme (Fin 2) R ⟶ SpecialLinear.groupScheme (Fin 2) R :=
  Corepresented.groupSchemeMap (SpecialLinear.corepresentableBy (Fin 2) R)
    (SpecialLinear.corepresentableBy (Fin 2) R) (conjTrans R g)

variable {R}

theorem pointsEquiv_conjMap (g : GL (Fin 2) R) (T : Over (Spec R))
    (x : T ⟶ (SpecialLinear.groupScheme (Fin 2) R).X) :
    Corepresented.pointsEquiv _ (SpecialLinear.corepresentableBy (Fin 2) R) T
        (x ≫ (conjMap R g).hom.hom) =
      matrixConj (Matrix.GeneralLinearGroup.map (algebraMap R ((algΓ R).obj T).unop) g)
        (Corepresented.pointsEquiv _ (SpecialLinear.corepresentableBy (Fin 2) R) T x) :=
  Corepresented.groupSchemeMap_points _ _ (conjTrans R g) x

theorem affinePointsEquiv_conjMap (g : GL (Fin 2) R) (S : CommAlgCat.{0} R)
    (x : (algSpec R).obj (op S) ⟶ (SpecialLinear.groupScheme (Fin 2) R).X) :
    SpecialLinear.affinePointsEquiv (Fin 2) R S (x ≫ (conjMap R g).hom.hom) =
      matrixConj (Matrix.GeneralLinearGroup.map (algebraMap R S) g)
        (SpecialLinear.affinePointsEquiv (Fin 2) R S x) :=
  Corepresented.groupSchemeMap_affinePoints _ _ (conjTrans R g) x

theorem conjMap_comp_conjMap (g h : GL (Fin 2) R) :
    conjMap R g ≫ conjMap R h = conjMap R (h * g) := by
  apply hom_ext_points
  intro T x
  apply (Corepresented.pointsEquiv _ (SpecialLinear.corepresentableBy (Fin 2) R) T).injective
  apply Subtype.ext
  rw [Grp.comp_hom_hom, ← Category.assoc, pointsEquiv_conjMap, pointsEquiv_conjMap,
    pointsEquiv_conjMap]
  simp only [coe_matrixConj, map_mul, mul_inv_rev, Units.val_mul, Matrix.mul_assoc]

theorem conjMap_one : conjMap R (1 : GL (Fin 2) R) = 𝟙 _ := by
  apply hom_ext_points
  intro T x
  apply (Corepresented.pointsEquiv _ (SpecialLinear.corepresentableBy (Fin 2) R) T).injective
  apply Subtype.ext
  rw [pointsEquiv_conjMap]
  simp

variable (R) in
/-- Conjugation by an invertible matrix, as an automorphism of `SL₂`. -/
def conjIso (g : GL (Fin 2) R) :
    SpecialLinear.groupScheme (Fin 2) R ≅ SpecialLinear.groupScheme (Fin 2) R where
  hom := conjMap R g
  inv := conjMap R g⁻¹
  hom_inv_id := by rw [conjMap_comp_conjMap, inv_mul_cancel, conjMap_one]
  inv_hom_id := by rw [conjMap_comp_conjMap, mul_inv_cancel, conjMap_one]

end Conjugation

/-! ### Centralizers of sections under automorphisms -/

section Centralizer

variable {S : Scheme.{0}} {G G' : GroupScheme S}

private theorem comp_hom_comp_inv (e : G ≅ G') {V : Over S} (w : V ⟶ G.X) :
    (w ≫ e.hom.hom.hom) ≫ e.inv.hom.hom = w := by
  rw [Category.assoc, ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom, Category.comp_id]

/-- An isomorphism carries the centralizer of a section to the centralizer of its image. -/
theorem pointCentralizer_comap (e : G ≅ G') (x : 𝟙_ (Over S) ⟶ G.X) :
    (G'.pointCentralizer (x ≫ e.hom.hom.hom)).comap e.hom = G.pointCentralizer x := by
  ext T c
  rw [SubgroupFunctor.mem_comap, mem_pointCentralizer, mem_pointCentralizer,
    ← Category.assoc, ← MonObj.mul_comp, ← MonObj.mul_comp]
  constructor
  · intro h
    have h' := congrArg (fun w => w ≫ e.inv.hom.hom) h
    simpa only [comp_hom_comp_inv] using h'
  · intro h
    rw [h]

end Centralizer

/-! ### Matrices of sections -/

section Sections

variable {F : Type} [Field F]

local notation "R" => CommRingCat.of F

/-- The matrix of a section conjugated by an invertible rational matrix. -/
theorem rationalCoordinates_conj (g : GL (Fin 2) F) (u : SectionPoints F (group F)) :
    rationalCoordinates (u ≫ (conjMap R g).hom.hom) = matrixConj g (rationalCoordinates u) := by
  have he : extendSection F (group F) F (u ≫ (conjMap R g).hom.hom) =
      extendSection F (group F) F u ≫ (conjMap R g).hom.hom := by
    change toUnit _ ≫ u ≫ (conjMap R g).hom.hom = (toUnit _ ≫ u) ≫ (conjMap R g).hom.hom
    rw [Category.assoc]
  rw [rationalCoordinates_apply, rationalCoordinates_apply, he, affinePointsEquiv_conjMap]
  apply Subtype.ext
  rw [coe_matrixConj, coe_matrixConj]
  congr 2

/-- The geometric class of a section is read off from its rational matrix. -/
theorem extendSection_closure (u : SectionPoints F (group F)) :
    extendSection F (group F) (AlgebraicClosure F) u = (coordinates F (AlgebraicClosure F)).symm
      (Matrix.SpecialLinearGroup.map (algebraMap F (AlgebraicClosure F)) (rationalCoordinates u)) :=
  (MulEquiv.eq_symm_apply _).mpr (coordinates_extendSection (AlgebraicClosure F) u)

end Sections

/-! ### Split tori are not elliptic -/

section Elliptic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

omit [NumberField F] in
/-- A rational character and cocharacter of the preimage torus with nonzero pairing give a
nonzero invariant form on the geometric cocharacters. -/
theorem not_isEllipticTorus_of_pairing (a : Choice F G) (χ₀ : characterLattice a.scTorus)
    (μ₀ : cocharacterLattice a.scTorus) (h : latticePairing a.scTorus χ₀ μ₀ ≠ 0) :
    ¬ IsEllipticTorus a := by
  intro ha
  let b := algebraBaseMap F (AlgebraicClosure F)
  let χ := characterLattice.baseChange b a.scTorus χ₀
  have hf := ha (latticePairing _ χ) (fun σ x => by
    rw [latticePairing_galoisRepresentation_right,
      characterLattice.galoisRepresentation_baseChange])
  apply h
  rw [← latticePairing_baseChange b a.scTorus χ₀ μ₀]
  exact LinearMap.congr_fun hf _

end Elliptic

/-! ### The derived group and the preimage projection -/

variable {F : Type} [Field F]

/-- `SL₂` is simply connected; the derived group of every choice is identified with it. -/
theorem choice_parts (a : Choice F (group F)) :
    IsSimplyConnected a.derived ∧ IsIso a.scToTorus := by
  have hG : IsSimplyConnected (group F) := SpecialLinear.isSimplyConnected (Fin 2) F
  have hid : IsDerivedSubgroup (𝟙 (group F)) :=
    ⟨(derivedSubgroup_total_admissible _).1,
      (SubgroupFunctor.range_id _).trans (semisimplePerfect F _ hG.isSemisimple).symm⟩
  refine ⟨hG.of_iso (a.isCover.isDerivedSubgroup.iso hid), ?_⟩
  have := Endoscopy.TransferFactor.isIso_derivedProjection F a hG
  have : IsIso (CommGroupScheme.groupHom a.scToTorus) :=
    inferInstanceAs (IsIso (pullback.snd (a.covering ≫ a.derivedInclusion) a.inclusion))
  exact CommGroupScheme.isIso_of_groupHom_isIso _

end Langlands.Stabilization.Elliptic.SL2
