import Langlands.Geometry.Building.TorusFiltration.CharacterRelationGaloisStatement
import Langlands.GroupScheme.Lie.GaloisTowerCharacterValue

/-! # Galois conjugation and the geometric character relation -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable
open scoped NNReal CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 60000
set_option maxRecDepth 4000
set_option quotPrecheck false

namespace Langlands.Geometry.Building

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffineHom S.toGrp.X.hom]

local notation "O" => fixedFieldIntegers F
local notation "K" => inertiaFixedField F
local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω
local notation "T" => torusUnramifiedBaseChange F S

private local instance unramifiedAffineHom : IsAffineHom (T).toGrp.X.hom := by
  change IsAffineHom (pullback.snd S.toGrp.X.hom (baseMap F K))
  infer_instance

omit [IsAffineHom S.toGrp.X.hom] in
private theorem pointValue_galois (σ : K ≃ₐ[F] K) (τ : Ω ≃ₐ[F] Ω)
    (χ χ' : characterLattice ((CommGroupScheme.baseChange (baseMap K Ω)).obj T))
    (g : rationalPoints (T).toGrp)
    (hp : (Lie.characterValue χ (rationalCoeffEquiv Ω (baseChanged K Ω (T).toGrp)
        (rationalExtend K Ω (T).toGrp (rationalConjugate F K S.toGrp σ g))) : Ω) =
      τ (Lie.characterValue χ' (rationalCoeffEquiv Ω (baseChanged K Ω (T).toGrp)
        (rationalExtend K Ω (T).toGrp g)) : Ω)) :
    (Lie.characterValue χ
      (torusGeometricPoint F T (rationalConjugate F K S.toGrp σ g)) : Ω) =
      τ (Lie.characterValue χ' (torusGeometricPoint F T g) : Ω) :=
  hp

private theorem tangentValue_galois (σ : K ≃ₐ[F] K) (τ : Ω ≃ₐ[F] Ω)
    (χ χ' : characterLattice ((CommGroupScheme.baseChange (baseMap K Ω)).obj T))
    (X : GenericLie O (T).toGrp)
    (ht : (Lie.characterValue χ
        ((Lie.kernelBaseChangeLinearEquiv K Ω (T).toGrp Ω).symm
          (lieKernelMapLinear (T).toGrp (Algebra.ofId K Ω)
            (Lie.baseChangeGaloisEquiv F K S.toGrp σ
              (GenericLie.equiv O (T).toGrp X)))).toMul.val).val.snd =
      τ (Lie.characterValue χ'
          ((Lie.kernelBaseChangeLinearEquiv K Ω (T).toGrp Ω).symm
            (lieKernelMapLinear (T).toGrp (Algebra.ofId K Ω)
              (GenericLie.equiv O (T).toGrp X))).toMul.val).val.snd) :
    (Lie.characterValue χ (torusGeometricTangent F T
      ((GenericLie.equiv O (T).toGrp).symm (Lie.baseChangeGaloisEquiv F K S.toGrp σ
        (GenericLie.equiv O (T).toGrp X)))).toMul.val).val.snd =
      τ (Lie.characterValue χ' (torusGeometricTangent F T X).toMul.val).val.snd :=
  ht

omit [IsAffineHom S.toGrp.X.hom] in
private theorem depth_of_conjugate (τ : Ω ≃ₐ[F] Ω) {s : ℝ≥0} {a b a' b' : Ω}
    (ha : a = τ a') (hb : b = τ b')
    (h : ((s : ℝ) : WithTop ℝ) ≤ ν (a' - 1 - b')) :
    ((s : ℝ) : WithTop ℝ) ≤ ν (a - 1 - b) := by
  rw [ha, hb, ← map_one τ, ← map_sub, ← map_sub, algebraicExtensionAddValuation_invariant F Ω τ]
  exact h

/-- The first-order character relation of a torus defined over the base
field is preserved by the coefficient Galois action on points and on the
Lie algebra. -/
theorem TorusMoyPrasadCharacterRelation.galois (σ : K ≃ₐ[F] K) {s : ℝ≥0}
    {g : rationalPoints (T).toGrp} {X : GenericLie O (T).toGrp}
    (h : TorusMoyPrasadCharacterRelation F T s g X) :
    TorusMoyPrasadCharacterRelation F T s (rationalConjugate F K S.toGrp σ g)
      ((GenericLie.equiv O (T).toGrp).symm
        (Lie.baseChangeGaloisEquiv F K S.toGrp σ (GenericLie.equiv O (T).toGrp X))) := by
  intro χ
  refine Exists.elim (exists_characterValue_galois F K Ω S σ (σ.liftNormal Ω)
    (fun x => σ.liftNormal_commutes Ω x) χ) (fun χ' hχ' => ?_)
  have e1 := pointValue_galois F S σ (σ.liftNormal Ω) χ χ' g (hχ'.1 g)
  have e2 := tangentValue_galois F S σ (σ.liftNormal Ω) χ χ' X
    (hχ'.2 (GenericLie.equiv O (T).toGrp X))
  exact depth_of_conjugate F (σ.liftNormal Ω) e1 e2 (h χ')

end Langlands.Geometry.Building

namespace Langlands.Geometry.Building

/-- The first-order geometric character relation of the base change of a commutative
affine group scheme to the maximal unramified extension is invariant under
`Gal(K/F)`: `TorusMoyPrasadCharacterRelationGaloisStatement` holds. -/
theorem torusMoyPrasadCharacterRelationGalois :
    TorusMoyPrasadCharacterRelationGaloisStatement.{u} :=
  fun F _ _ _ _ S _ σ _ _ _ h => TorusMoyPrasadCharacterRelation.galois F S σ h

end Langlands.Geometry.Building
