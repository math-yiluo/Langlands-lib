import Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.ParabolicOrder
import Langlands.GroupScheme.Absolute.CocharacterDescentGroup
import Langlands.GroupScheme.CocharacterAffineTransport
import Langlands.GroupScheme.MatrixRepresentation.IntertwinerTransport

/-! # Scalar base change for the Laurent orbit vector -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj

universe u

namespace Langlands.GroupScheme.MatrixRepresentation

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
  {G : GroupScheme (Spec (CommRingCat.of k))}
  {n : Type} [Fintype n] [DecidableEq n]

local notation "b" => algebraBaseMap k K
local notation "Gₖ" => Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G

private theorem laurentGmPoint_eq_universalPoint :
    Dynamic.CocharacterWeights.laurentGmPoint (k := K) K =
      (GaloisCocharacterDescent.laurentAffineIso K).hom ≫ Gm.laurentPoint K := by
  let R := CommRingCat.of K
  let B := CommRingCat.of (LaurentPolynomial K)
  let f : Spec B ⟶ Spec R := Dynamic.CocharacterWeights.testMap (k := K) (LaurentPolynomial K)
  let g : Spec B ⟶ Spec R := Gm.laurentStructure R
  let h : Over.mk f ⟶ Over.mk g := (GaloisCocharacterDescent.laurentAffineIso K).hom
  have hl : h.left = Spec.map (𝟙 B) := by
    change 𝟙 (Spec B) = Spec.map (𝟙 B)
    exact (Spec.map_id B).symm
  change Dynamic.CocharacterWeights.laurentGmPoint (k := K) K = h ≫ Gm.laurentPoint K
  apply (Gm.affinePointsEquiv f).injective
  have hv := Gm.affinePointsEquiv_naturality_of_left (𝟙 B) h hl (Gm.laurentPoint K)
  rw [hv]
  apply Units.ext
  exact (congrArg Units.val (Dynamic.CocharacterWeights.affinePointsEquiv_laurentGmPoint K)).trans
    (Gm.affinePointsEquiv_universalPoint R).symm

private theorem affineBaseChangeEquiv_laurentGmPoint
    (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ Gₖ) :
    Lie.affineBaseChangeEquiv k K G (LaurentPolynomial K)
      (Dynamic.CocharacterWeights.laurentGmPoint (k := K) K ≫ χ.hom.hom) =
        GaloisCocharacterDescent.universalValue k K G χ := by
  apply Over.OverMorphism.ext
  rw [Lie.affineBaseChangeEquiv_left, laurentGmPoint_eq_universalPoint]
  change _ =
    𝟙 _ ≫ (Gm.laurentPoint K ≫ χ.hom.hom).left ≫ pullback.fst G.X.hom b
  simp only [Over.comp_left]
  rfl

/-- The extension-field Laurent orbit of a vector from the ground field is
the ground-field representation evaluated on the corresponding affine point. -/
theorem cocharacterOrbitVector_eq_universalValue
    (ρ : MatrixRepresentation G n) (χ : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ Gₖ)
    (v : n → k) :
    (ρ.baseChange b).cocharacterOrbitVector χ (fun i => algebraMap k K (v i)) =
      ρ.affineAction (CommAlgCat.of (CommRingCat.of k) (LaurentPolynomial K))
        (GaloisCocharacterDescent.universalValue k K G χ)
        (fun i => algebraMap k (LaurentPolynomial K) (v i)) := by
  unfold cocharacterOrbitVector
  rw [affineAction_apply, affineAction_apply, affineMatrix_baseChange_fintype,
    affineBaseChangeEquiv_laurentGmPoint]
  rfl

/-- Base change of a ground-field cocharacter extends each Laurent coefficient
of its orbit on a ground-field vector. -/
theorem cocharacterOrbitVector_baseChange (ρ : MatrixRepresentation G n)
    (χ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) (v : n → k) :
    (ρ.baseChange b).cocharacterOrbitVector (Dynamic.baseChangeCocharacter b χ)
      (fun i => algebraMap k K (v i)) =
      fun i => LaurentGaloisDescent.extend k K (ρ.cocharacterOrbitVector χ v i) := by
  let t := Dynamic.CocharacterWeights.laurentGmPoint (k := k) k ≫ χ.hom.hom
  let f := GaloisCocharacterDescent.extendAlg k K
  have ht : GaloisCocharacterDescent.universalValue k K G
      (Dynamic.baseChangeCocharacter b χ) = Lie.affineMap G f t := by
    change GaloisCocharacterDescent.universalValue k K G
      (Dynamic.baseChangeCocharacter b χ) = Lie.affineMap G f
        (Dynamic.CocharacterWeights.laurentGmPoint (k := k) k ≫ χ.hom.hom)
    rw [laurentGmPoint_eq_universalPoint]
    erw [Category.assoc]
    exact GaloisCocharacterDescent.baseChangedMorphism_universal k K G χ.hom.hom
  have hv : (fun i => algebraMap k (LaurentPolynomial K) (v i)) =
      fun i => f (LaurentPolynomial.C (v i)) := funext fun i => (f.commutes (v i)).symm
  rw [cocharacterOrbitVector_eq_universalValue, ht, hv]
  exact ρ.affineAction_naturality (CommAlgCat.ofHom f) t (fun i => LaurentPolynomial.C (v i))

end Langlands.GroupScheme.MatrixRepresentation
