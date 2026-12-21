import Langlands.Endoscopy.Weighted.TameCocycleMatching
import Langlands.Endoscopy.Weighted.ArithmeticTorusExplicit
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent

/-! # Character values of points built from cocharacters -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Langlands.Ngo.Nonstandard
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false

universe u

variable {F : Type u} [Field F]

local notation "Ω" => SeparableClosure F

/-- Character values are multiplicative in the point. -/
theorem geometricValue_mul {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (χ : geometricCharacters T) (t t' : affinePoints T.toGrp (CommAlgCat.of F Ω)) :
    geometricValue χ (t * t') = geometricValue χ t * geometricValue χ t' := by
  rw [geometricValue, geometricValue, geometricValue, map_mul, Lie.characterValue,
    Lie.characterValue, Lie.characterValue, MonObj.mul_comp, map_mul]

/-- The value of a character at the identity is `1`. -/
theorem geometricValue_one {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (χ : geometricCharacters T) :
    geometricValue χ (1 : affinePoints T.toGrp (CommAlgCat.of F Ω)) = 1 := by
  rw [geometricValue, map_one, Lie.characterValue, MonObj.one_comp, map_one]

/-- Evaluation of a character, as a monoid homomorphism on points. -/
def geometricValueHom {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (χ : geometricCharacters T) : affinePoints T.toGrp (CommAlgCat.of F Ω) →* Ωˣ where
  toFun := geometricValue χ
  map_one' := geometricValue_one χ
  map_mul' := geometricValue_mul χ

@[simp] theorem geometricValueHom_apply {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (χ : geometricCharacters T) (t : affinePoints T.toGrp (CommAlgCat.of F Ω)) :
    geometricValueHom χ t = geometricValue χ t := rfl

/-- The structure map of the affine test scheme of `Ω` over itself is the identity. -/
private theorem spec_algebraMap_self :
    Spec.map (CommRingCat.ofHom (algebraMap Ω Ω)) = 𝟙 (Spec (CommRingCat.of Ω)) :=
  Spec.map_id _

/-- A character takes the value `x ^ ⟨χ, ν⟩` at the point `ν(x)`. -/
theorem geometricValue_coefficientEvaluation_tmul
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (χ : geometricCharacters T) (x : Additive Ωˣ)
    (ν : cocharacterLattice (baseChanged F Ω T)) :
    geometricValue χ (coefficientEvaluation F Ω T (x ⊗ₜ[ULift.{u} ℤ] ν)).toMul =
      x.toMul ^ latticePairing _ χ ν := by
  obtain ⟨s, hs⟩ : ∃ s, (Lie.affineBaseChangeEquiv F Ω T.toGrp Ω).symm
      (coefficientEvaluation F Ω T (x ⊗ₜ[ULift.{u} ℤ] ν)).toMul = s := ⟨_, rfl⟩
  obtain ⟨p, hp⟩ : ∃ p, (unitsPointEquiv Ω x).toMul = p := ⟨_, rfl⟩
  have hfst : s.left ≫ Limits.pullback.fst T.X.hom (algebraBaseMap F Ω) =
      (p ≫ (CommGroupScheme.groupHom ν).hom.hom).left ≫
        Limits.pullback.fst T.X.hom (algebraBaseMap F Ω) := by
    have h : Lie.affineBaseChangeEquiv F Ω T.toGrp Ω s =
        (coefficientEvaluation F Ω T (x ⊗ₜ[ULift.{u} ℤ] ν)).toMul := by
      rw [← hs, MulEquiv.apply_symm_apply]
    have h2 := Lie.affineBaseChangeEquiv_left F Ω T.toGrp Ω s
    rw [h, coefficientEvaluation_tmul_left, hp] at h2
    rw [← h2, Over.comp_left, Category.assoc]
  have hleft : s.left = (p ≫ (CommGroupScheme.groupHom ν).hom.hom).left := by
    apply Limits.pullback.hom_ext hfst
    have h1 := Over.w s
    have h2 := Over.w (p ≫ (CommGroupScheme.groupHom ν).hom.hom)
    refine h1.trans (Eq.trans ?_ h2.symm)
    exact spec_algebraMap_self
  have hx : x.toMul = Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of Ω))) p := by
    rw [← hp]
    change x.toMul = Gm.affinePointsEquiv (𝟙 _)
      ((Gm.affinePointsEquiv (𝟙 (Spec (CommRingCat.of Ω)))).symm x.toMul)
    exact (MulEquiv.apply_symm_apply _ _).symm
  rw [hx, ← map_zpow, ← gmEndEquiv_symm_comp, latticePairing_apply, AddEquiv.symm_apply_apply,
    comp_groupHom_comp]
  have hv : geometricValue χ (coefficientEvaluation F Ω T (x ⊗ₜ[ULift.{u} ℤ] ν)).toMul =
      Gm.affinePointsEquiv _ (s ≫ (CommGroupScheme.groupHom χ).hom.hom) := by
    rw [← hs]
    rfl
  rw [hv]
  apply Units.ext
  rw [Gm.affinePointsEquiv_val, Gm.affinePointsEquiv_val, Gm.pointsEquiv_val, Gm.pointsEquiv_val,
    Over.comp_left, Over.comp_left, hleft]
  rfl

/-- A character takes the value `∏ xᵢ ^ ⟨χ, νᵢ⟩` at the point `∑ xᵢ ⊗ νᵢ`. -/
theorem geometricValue_coefficientEvaluation_sum
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (χ : geometricCharacters T)
    {J : Type*} (s : Finset J) (x : J → Additive Ωˣ)
    (ν : J → cocharacterLattice (baseChanged F Ω T)) :
    geometricValue χ (coefficientEvaluation F Ω T (∑ i ∈ s, x i ⊗ₜ[ULift.{u} ℤ] ν i)).toMul =
      ∏ i ∈ s, (x i).toMul ^ latticePairing _ χ (ν i) := by
  rw [map_sum, toMul_sum, ← geometricValueHom_apply, map_prod]
  simp only [geometricValueHom_apply, geometricValue_coefficientEvaluation_tmul]

/-- Galois conjugation of points corresponds to the Galois action on characters:
`χ(σ t) = σ((σ⁻¹ χ)(t))`. -/
theorem geometricValue_smul {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (σ : Gal(Ω/F)) (χ : geometricCharacters T) (t : affinePoints T.toGrp (CommAlgCat.of F Ω)) :
    (geometricValue χ (σ • t) : Ω) =
      σ (geometricValue (characterLattice.galoisRepresentation F Ω T σ⁻¹ χ) t : Ω) := by
  obtain ⟨s, rfl⟩ := (Lie.affineBaseChangeEquiv F Ω T.toGrp Ω).surjective t
  have h : σ • Lie.affineBaseChangeEquiv F Ω T.toGrp Ω s =
      Lie.affineBaseChangeEquiv F Ω T.toGrp Ω
        (EquivariantCharacterValueDescent.inverseConjugate F Ω T σ⁻¹ s) := by
    rw [EquivariantCharacterValueDescent.affineBaseChangeEquiv_inverseConjugate]
    rfl
  rw [h, geometricValue, geometricValue, MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply,
    EquivariantCharacterValueDescent.characterValue_inverseConjugate]
  rfl

end Langlands.Endoscopy.Weighted
