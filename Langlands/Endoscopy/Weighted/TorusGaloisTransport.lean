import Langlands.Endoscopy.Weighted.FacetUnramified
import Langlands.GroupScheme.Lie.RootOrbitCharacterAction

/-! # Galois transport of split torus points and tangent vectors -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe u

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] (T : CommGroupScheme (Spec (CommRingCat.of F)))

local notation "K" => SeparableClosure F
local notation "TK" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap F K)) T
local notation "bc" => GroupScheme.baseChange (algebraBaseMap F K)

/-- Coefficient transport of a split torus point, through the torus over `F`. -/
def torusPoint (σ : K ≃ₐ[F] K) (h : Lie.AffinePoints (TK).toGrp K) :
    Lie.AffinePoints (TK).toGrp K :=
  (Lie.affineBaseChangeEquiv F K T.toGrp K).symm
    (Lie.affineMap T.toGrp σ.toAlgHom (Lie.affineBaseChangeEquiv F K T.toGrp K h))

/-- Coefficient transport of a split torus tangent vector, through the torus over `F`. -/
def torusTangent (σ : K ≃ₐ[F] K) (ξ : lieKernel (TK).toGrp K) : lieKernel (TK).toGrp K :=
  (Lie.kernelBaseChangeEquiv F K T.toGrp K).symm
    (lieKernelMap T.toGrp σ.toAlgHom (Lie.kernelBaseChangeEquiv F K T.toGrp K ξ))

theorem affineBaseChangeEquiv_torusPoint (σ : K ≃ₐ[F] K) (h : Lie.AffinePoints (TK).toGrp K) :
    Lie.affineBaseChangeEquiv F K T.toGrp K (torusPoint T σ h) =
      Lie.affineMap T.toGrp σ.toAlgHom (Lie.affineBaseChangeEquiv F K T.toGrp K h) :=
  MulEquiv.apply_symm_apply _ _

theorem affineBaseChangeEquiv_torusTangent (σ : K ≃ₐ[F] K) (ξ : lieKernel (TK).toGrp K) :
    Lie.affineBaseChangeEquiv F K T.toGrp (DualNumber K) (torusTangent T σ ξ).val =
      Lie.affineMap T.toGrp (GeneralLinear.DualNumber.coefficientAlgMap
        (R := CommRingCat.of F) σ.toAlgHom)
        (Lie.affineBaseChangeEquiv F K T.toGrp (DualNumber K) ξ.val) :=
  congrArg Subtype.val (MulEquiv.apply_symm_apply (Lie.kernelBaseChangeEquiv F K T.toGrp K)
    (lieKernelMap T.toGrp σ.toAlgHom (Lie.kernelBaseChangeEquiv F K T.toGrp K ξ)))

theorem torusPoint_character (σ : K ≃ₐ[F] K) (χ : characterLattice TK)
    (h : Lie.AffinePoints (TK).toGrp K) :
    (Lie.characterValue (characterLattice.galoisRepresentation F K T σ χ)
      (torusPoint T σ h) : K) = σ (Lie.characterValue χ h : K) := by
  let f : K →ₐ[K] Lie.GaloisTestAlgebra σ K :=
    { toRingHom := σ.toAlgHom.toRingHom
      commutes' _ := rfl }
  have hp : Lie.galoisTestPoint F K σ K T.toGrp (torusPoint T σ h) =
      Lie.affineMap (TK).toGrp f h := by
    apply (Lie.affineBaseChangeEquiv F K T.toGrp (Lie.GaloisTestAlgebra σ K)).injective
    refine (Lie.affineBaseChangeEquiv_galoisTestPoint F K σ K T.toGrp _).trans ?_
    refine (affineBaseChangeEquiv_torusPoint T σ h).trans ?_
    exact (Lie.affineBaseChangeEquiv_naturality F K T.toGrp f h).symm
  rw [Lie.characterValue_galoisRepresentation, hp,
    CoordinateWeights.characterValue_affineMap]
  rfl

theorem torusTangent_character (σ : K ≃ₐ[F] K) (χ : characterLattice TK)
    (ξ : lieKernel (TK).toGrp K) :
    (Lie.characterValue (characterLattice.galoisRepresentation F K T σ χ)
      (torusTangent T σ ξ).val : DualNumber K).snd =
      σ (Lie.characterValue χ ξ.val : DualNumber K).snd := by
  let f : DualNumber K →ₐ[K] Lie.GaloisTestAlgebra σ (DualNumber K) := {
    toRingHom := (GeneralLinear.DualNumber.coefficientAlgMap
      (R := CommRingCat.of F) σ.toAlgHom).toRingHom
    commutes' a := TrivSqZeroExt.ext rfl (map_zero σ) }
  have hp : Lie.galoisTestPoint F K σ (DualNumber K) T.toGrp (torusTangent T σ ξ).val =
      Lie.affineMap (TK).toGrp f ξ.val := by
    apply (Lie.affineBaseChangeEquiv F K T.toGrp
      (Lie.GaloisTestAlgebra σ (DualNumber K))).injective
    refine (Lie.affineBaseChangeEquiv_galoisTestPoint F K σ (DualNumber K) T.toGrp _).trans ?_
    refine (affineBaseChangeEquiv_torusTangent T σ ξ).trans ?_
    exact (Lie.affineBaseChangeEquiv_naturality F K T.toGrp f ξ.val).symm
  rw [Lie.characterValue_galoisRepresentation, hp,
    CoordinateWeights.characterValue_affineMap]
  rfl

variable {M : GroupScheme (Spec (CommRingCat.of F))} (i : T.toGrp ⟶ M)

theorem affineMap_comp_hom {A B : Type u} [CommRing A] [CommRing B] [Algebra F A]
    [Algebra F B] (f : A →ₐ[F] B) (x : Lie.AffinePoints T.toGrp A) :
    Lie.affineMap M f (x ≫ i.hom.hom) = Lie.affineMap T.toGrp f x ≫ i.hom.hom := by
  simp only [Lie.affineMap_apply, Category.assoc]

theorem smul_torus [IsAffineHom M.X.hom] (σ : K ≃ₐ[F] K) (h : Lie.AffinePoints (TK).toGrp K) :
    σ • Lie.affineBaseChangeEquiv F K M K (h ≫ ((bc).map i).hom.hom) =
      Lie.affineBaseChangeEquiv F K M K (torusPoint T σ h ≫ ((bc).map i).hom.hom) := by
  rw [affineBaseChangeEquiv_comp_baseChange, affineBaseChangeEquiv_comp_baseChange,
    affineBaseChangeEquiv_torusPoint]
  exact affineMap_comp_hom T i σ.toAlgHom _

theorem galois_toral [IsAffineHom M.X.hom] (σ : K ≃ₐ[F] K) (ξ : lieKernel (TK).toGrp K) :
    Lie.baseChangeGaloisEquiv F K M σ (Additive.ofMul (Lie.targetMap ((bc).map i) K ξ)) =
      Additive.ofMul (Lie.targetMap ((bc).map i) K (torusTangent T σ ξ)) := by
  rw [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.symm_apply_eq]
  apply Additive.toMul.injective
  apply Subtype.ext
  have key : Lie.affineMap M (GeneralLinear.DualNumber.coefficientAlgMap
        (R := CommRingCat.of F) σ.toAlgHom)
        (Lie.affineBaseChangeEquiv F K M (DualNumber K) (ξ.val ≫ ((bc).map i).hom.hom)) =
      Lie.affineBaseChangeEquiv F K M (DualNumber K)
        ((torusTangent T σ ξ).val ≫ ((bc).map i).hom.hom) := by
    rw [affineBaseChangeEquiv_comp_baseChange F K i ξ.val,
      affineBaseChangeEquiv_comp_baseChange F K i (torusTangent T σ ξ).val,
      affineBaseChangeEquiv_torusTangent]
    exact affineMap_comp_hom T i _ _
  exact key

end Langlands.Endoscopy.Weighted.Facet
