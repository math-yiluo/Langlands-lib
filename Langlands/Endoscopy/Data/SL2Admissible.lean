import Langlands.Endoscopy.Data.RankOneAdmissible
import Langlands.Endoscopy.Data.SL2EndoscopicGroup
import Langlands.Endoscopy.EllipticSL2.SchemeProof

/-! # Admissible embeddings for elliptic SL₂ -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.Data.SL2EllipticTorus

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Multiplicative
open GroupScheme.TorusPointsTensorGalois LocalDuality TransferFactor Parameter
open scoped _root_.CategoryTheory.MonObj

universe u

variable (F K : Type u) [Field F] [CharZero F] [Field K] [Algebra F K] [IsSepClosure F K]

local notation "S" => SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)

local instance slAffine : IsAffineHom (S).X.hom :=
  (SpecialLinear.isSimplyConnected (Fin 2) F).isSemisimple.isConnectedReductive.isAffineHom

local instance slSmooth : Smooth (S).X.hom :=
  (SpecialLinear.isSimplyConnected (Fin 2) F).isSemisimple.isConnectedReductive.smooth

/-- Pinning data of the matrix group SL₂ over the chosen splitting field. -/
abbrev AmbientPinning := GaloisPinningData F K (SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F))

variable (dG : AmbientPinning F K)
local notation "YG" => cocharacterLattice dG.toSplitPinning.torus

/-- Evaluate a dual point at the oriented generator of the pinned SL₂
cocharacter lattice and take its diagonal matrix in the adjoint model. -/
def ambientDualTorus (c : YG ≃+ ℤ) : (Multiplicative (YG) →* ℂˣ) →* ComplexGL 3 where
  toFun t := torus (t (ofAdd (c.symm 1)))
  map_one' := map_one torus
  map_mul' _ _ := map_mul torus _ _

section Quadratic

variable (E : Type u) [Field E] [Algebra F E] [FiniteDimensional F E]
  (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)

local notation "H" => WeilGm.normOneCommGroupScheme (CommRingCat.of F) E
local notation "hH" => WeilGm.normOne_isTorus_of_finite_separable F E
local instance matchingQuadraticAffine : IsAffineHom (H).toGrp.X.hom :=
  (hH).isConnectedReductive_of_fieldSplitting.isAffineHom
local instance matchingQuadraticSmooth : Smooth (H).toGrp.X.hom := (hH).smooth
local notation "dH" => torusSplitting F K (H) (hH)
local notation "YH" => cocharacterLattice (Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F K)) (H))
local notation "cH" => quadraticCoordinate F E K h₂ τ

/-- Identify the two cocharacter lattices by their respective coordinates. -/
def quadraticLatticeEquiv (c : YG ≃+ ℤ) : YH ≃+ YG := (cH).trans c.symm

theorem quadratic_isCompatibleDualTori (c : YG ≃+ ℤ) :
    IsCompatibleDualTori dG (dH) (ambientDualTorus F K dG c)
      (dualEmbedding F E K h₂ τ) (quadraticLatticeEquiv F K dG E h₂ τ c).toAddMonoidHom := by
  constructor
  · intro t
    change torus (t (ofAdd (c.symm ((cH) ((cH).symm 1))))) = torus (t (ofAdd (c.symm 1)))
    rw [AddEquiv.apply_symm_apply]
  · intro j
    exact ((torusSplitting_isEmpty F K (H) (hH)).false j).elim

variable {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)) (hi : IsMaximalTorus i)
  (f : WeilGm.normOneCommGroupScheme (CommRingCat.of F) E ≅ T)

include hi h₂ τ in
theorem quadratic_isAdmissibleEmbedding (ℓ : YH ≃+ YG) :
    IsAdmissibleEmbedding dG (dH) ℓ.toAddMonoidHom i (𝟙 (H).toGrp) f.hom :=
  isAdmissibleEmbedding_of_rankOne dG (dH) (SpecialLinear.isSimplyConnected (Fin 2) F)
    i hi (𝟙 (H).toGrp) (isMaximalTorus_identity F (H) (hH)) f (cH) ℓ

include hi h₂ τ f in
theorem exists_ambientCoordinate : Nonempty (YG ≃+ ℤ) := by
  obtain ⟨_, e, _⟩ := exists_inner_torus_iso dG i hi
  exact ⟨(pinnedTorusComparison dG (dH) (Iso.refl _) f e).symm.trans (cH)⟩

include hi h₂ τ in
theorem quadratic_isImage (ℓ : YH ≃+ YG)
    (z : affinePoints (H).toGrp (CommAlgCat.of F F)) :
    IsImage (G' := S) dG (dH) ℓ.toAddMonoidHom (MulEquiv.refl _) z
      (affinePointsTarget T.toGrp i (CommAlgCat.of F F)
        (affinePointsTarget (H).toGrp (CommGroupScheme.groupHom f.hom)
          (CommAlgCat.of F F) z)) := by
  refine ⟨T, H, i, 𝟙 _, f.hom, z, 1, quadratic_isAdmissibleEmbedding F K dG E h₂ τ i hi f ℓ,
    ?_, ?_⟩
  · change z ≫ 𝟙 _ = z
    rw [Category.comp_id]
  · simp only [MulEquiv.refl_apply, one_mul, inv_one, mul_one, GaloisPoint.extend,
      affinePointMap_apply, affinePointsTarget_apply, Category.assoc]

end Quadratic

open EllipticSL2

variable (d : F) [Fact (¬ IsSquare d)] (τ : Extension d →ₐ[F] K)
local notation "A" => schemeTorus d
local notation "hd" => WeilGm.normOne_isTorus_of_finite_separable F (Extension d)
local instance schemeAffine : IsAffineHom (A).toGrp.X.hom :=
  (hd).isConnectedReductive_of_fieldSplitting.isAffineHom
local instance schemeSmooth : Smooth (A).toGrp.X.hom := (hd).smooth
local notation "dA" => torusSplitting F K (A) (hd)
local notation "Y₀" => cocharacterLattice (Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F K)) (A))
omit [Fact (¬ IsSquare d)] [CharZero F] in
private theorem extension_degree : Module.finrank F (Extension d) = 2 := by
  apply QuadraticAlgebra.finrank_eq_two

local notation "two" => extension_degree F d

/-- Use the actual multiplication representation as the maximal torus
in a choice for the algebraic fundamental group. -/
def ellipticChoice : AlgebraicFundamentalGroup.Choice F (S) :=
  let a := (AlgebraicFundamentalGroup.nonempty_choice F (S)
    (SpecialLinear.isSimplyConnected (Fin 2) F).isSemisimple.isConnectedReductive).some
  { a with
    torus := schemeTorus d
    inclusion := schemeEmbed d
    isMaximal := (EllipticSL2.scheme F d).2.2.1 }

include τ in
theorem scheme_isAdmissibleEmbedding (ℓ : Y₀ ≃+ YG) :
    IsAdmissibleEmbedding dG (dA) ℓ.toAddMonoidHom (schemeEmbed d) (𝟙 (A).toGrp) (𝟙 (A)) :=
  quadratic_isAdmissibleEmbedding F K dG (Extension d) two τ (schemeEmbed d)
    (EllipticSL2.scheme F d).2.2.1 (Iso.refl (A)) ℓ

include τ in
theorem scheme_isImage (ℓ : Y₀ ≃+ YG) (z : affinePoints (A).toGrp (CommAlgCat.of F F)) :
    IsImage (G' := S) dG (dA) ℓ.toAddMonoidHom (MulEquiv.refl _) z
      (affinePointsTarget (A).toGrp (schemeEmbed d) (CommAlgCat.of F F) z) := by
  have h := quadratic_isImage F K dG (Extension d) two τ (schemeEmbed d)
    (EllipticSL2.scheme F d).2.2.1 (Iso.refl (A)) ℓ z
  have hi : affinePointsTarget (A).toGrp (CommGroupScheme.groupHom (𝟙 (A)))
      (CommAlgCat.of F F) z = z := by
    change z ≫ 𝟙 _ = z
    rw [Category.comp_id]
  rw [Iso.refl_hom, hi] at h
  exact h

theorem exists_scheme_matching :
    ∃ (c : YG ≃+ ℤ),
      let ℓ := quadraticLatticeEquiv F K dG (Extension d) two τ c
      IsCompatibleDualTori dG (dA) (ambientDualTorus F K dG c)
        (dualEmbedding F (Extension d) K two τ) ℓ.toAddMonoidHom ∧
      IsAdmissibleEmbedding dG (dA) ℓ.toAddMonoidHom (schemeEmbed d) (𝟙 (A).toGrp) (𝟙 (A)) ∧
      ∀ z : affinePoints (A).toGrp (CommAlgCat.of F F),
        IsImage (G' := S) dG (dA) ℓ.toAddMonoidHom (MulEquiv.refl _) z
          (affinePointsTarget (A).toGrp (schemeEmbed d) (CommAlgCat.of F F) z) := by
  obtain ⟨c⟩ := exists_ambientCoordinate F K dG (Extension d) two τ (schemeEmbed d)
    (EllipticSL2.scheme F d).2.2.1 (Iso.refl (A))
  exact ⟨c, quadratic_isCompatibleDualTori F K dG (Extension d) two τ c,
    scheme_isAdmissibleEmbedding F K dG d τ _, scheme_isImage F K dG d τ _⟩

end Langlands.Endoscopy.Data.SL2EllipticTorus
