import Langlands.Endoscopy.Weighted.TameCharacterValue
import Langlands.Endoscopy.Weighted.TameNormPoint

/-! # The unramified point attached to a cocharacter split by a Kummer field -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open GroupScheme.TorusPointsTensorGalois Langlands.Ngo.Nonstandard
open ValuativeRel LocalGalois.Separable Geometry.Building Geometry.Building.Kottwitz
open GaloisPoint
open scoped CategoryTheory.MonObj TensorProduct

set_option backward.isDefEq.respectTransparency false

universe u

section Permutation

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "Ω" => SeparableClosure F

/-- The character values of the permutation point `∑_r c(r) ⊗ r x`, after extending
coefficients to `Ω`: `χ ↦ ∏_r c(r) ^ ⟨χ, r x⟩`. -/
theorem geometricValue_permutationPoint' (E : IntermediateField F Ω) [FiniteDimensional F E]
    [IsGalois F E] [Fintype Gal(E/F)] (A : Type u) [Field A] [Algebra F A] [Algebra E A]
    [Algebra A Ω] [IsScalarTower F E A] [IsScalarTower F A Ω] [IsScalarTower E A Ω]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (hE : IsSplitTorus (baseChanged F E T).toGrp) (x : cocharacterLattice (baseChanged F E T))
    (c : Gal(E/F) → Additive Aˣ) (χ : geometricCharacters T) :
    geometricValue χ
        (relativeExtend F A Ω T.toGrp (ArithmeticComparison.permutationPoint F E A T x c)) =
      ∏ r, Units.map (algebraMap A Ω).toMonoidHom (c r).toMul ^
        latticePairing _ χ (cocharacterLattice.towerExtension F E Ω T
          (cocharacterLattice.galoisRepresentation F E T r x)) := by
  have : IsAffine T.X.left := torusIsAffine F T hT
  rw [ArithmeticComparison.permutationPoint,
    InducedCocharacterBasis.relativeExtend_coefficientEvaluation_sum,
    geometricValue_coefficientEvaluation_sum]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [toMul_ofMul, extendGeometricCocharacters_extend F E A Ω T
      (hE.baseChange_fieldTower F E Ω T.toGrp)
      (InducedCocharacterBasis.not_isOfFinOrder_uniformizer F E),
    ArithmeticComparison.extend_eq_tower]

/-- The character values of the permutation point `∑_r c(r) ⊗ r x`, after extending
coefficients to `Ω`: `χ ↦ ∏_r c(r) ^ ⟨r̃⁻¹ χ, x⟩` for lifts `r̃` of `r` to `Ω`. -/
theorem geometricValue_permutationPoint (E : IntermediateField F Ω) [FiniteDimensional F E]
    [IsGalois F E] [Fintype Gal(E/F)] (A : Type u) [Field A] [Algebra F A] [Algebra E A]
    [Algebra A Ω] [IsScalarTower F E A] [IsScalarTower F A Ω] [IsScalarTower E A Ω]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (hE : IsSplitTorus (baseChanged F E T).toGrp) (x : cocharacterLattice (baseChanged F E T))
    (c : Gal(E/F) → Additive Aˣ) (χ : geometricCharacters T) :
    geometricValue χ
        (relativeExtend F A Ω T.toGrp (ArithmeticComparison.permutationPoint F E A T x c)) =
      ∏ r, Units.map (algebraMap A Ω).toMonoidHom (c r).toMul ^
        latticePairing _ (characterLattice.galoisRepresentation F Ω T (r.liftNormal Ω)⁻¹ χ)
          (cocharacterLattice.towerExtension F E Ω T x) := by
  rw [geometricValue_permutationPoint' F E A T hT hE x c χ]
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [cocharacterLattice.towerExtension_galois F E Ω T hE r (r.liftNormal Ω)
      (fun a => r.liftNormal_commutes Ω a),
    latticePairing_galoisRepresentation_right]

end Permutation

section Kummer

open Henniart.Laumon LocalDuality Representation

variable {k : Type*} [Field k] [Finite k] {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : FieldFrame k F}
  (B : TameFrame A) (n : TameIndex (ringChar k))

local notation "Ω" => SeparableClosure F

/-- The factor `g(ϖ_n) ^ ⟨χ, g x⟩` attached to `g ∈ Gal(E_n/F)`, a cocharacter `x` of
`T_{E_n}` and a character `χ` of `T_Ω`. -/
def TameFrame.kummerFactor (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (x : cocharacterLattice (baseChanged F (B.kummerField n) T)) (χ : geometricCharacters T)
    (g : Gal(B.kummerField n/F)) : Ω :=
  ((g ⟨B.root n, B.root_mem_kummerField n⟩ : B.kummerField n) : Ω) ^
    latticePairing _ χ (cocharacterLattice.towerExtension F (B.kummerField n) Ω T
      (cocharacterLattice.galoisRepresentation F (B.kummerField n) T g x))

open scoped Classical in
/-- A cocharacter `x` of a torus split over the Kummer field `E_n` gives a point of the
torus over the maximal unramified extension. Its character values are
`∏_{r ∈ Gal(E_n/F(μ_n))} r(ϖ_n) ^ ⟨χ, r x⟩`, and its Kottwitz value is the inertia
projection of a cocharacter with the same class in full coinvariants as `x`. -/
theorem TameFrame.exists_kummerPoint [Fintype Gal(B.kummerField n/F)]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (hE : IsSplitTorus (baseChanged F (B.kummerField n) T).toGrp)
    (x : cocharacterLattice (baseChanged F (B.kummerField n) T)) :
    ∃ t : torusKPoints F F T,
      (∀ χ : geometricCharacters T,
        (geometricValue χ
            (affinePointMap T.toGrp (CommAlgCat.ofHom (inertiaFixedField F).val) t) : Ω) =
          ∏ r ∈ Finset.univ.filter (· ∈ B.kummerInertia n), B.kummerFactor n T x χ r) ∧
      ∃ y, (torusKottwitz F F T hT t).toAdd =
          inertiaProjection F (UnramifiedClosure F) Ω (torusAction F Ω T) y ∧
        Coinvariants.mk (torusAction F Ω T) y = Coinvariants.mk (torusAction F Ω T)
          (cocharacterLattice.towerExtension F (B.kummerField n) Ω T x) := by
  classical
  obtain ⟨t, ht, hy⟩ := ArithmeticComparison.frobenius_value F (B.kummerField n)
    (B.kummerField n) le_rfl le_sup_right T hT hE x (B.inertiaFamily n)
    (B.inertiaFamily_equivariant n) A.uniformizerUnit A.normalizedUnitOrder_uniformizerUnit
    (B.inertiaFamily_valuation n)
  refine ⟨t, fun χ => ?_, hy⟩
  let : Algebra (B.kummerField n) (B.kummerField n) :=
    (IntermediateField.inclusion (le_refl (B.kummerField n))).toAlgebra
  have : IsScalarTower F (B.kummerField n) (B.kummerField n) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : IsScalarTower (B.kummerField n) (B.kummerField n) Ω :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  rw [ht, geometricValue_permutationPoint' F (B.kummerField n) (B.kummerField n) T hT hE x,
    Units.coe_prod, Finset.prod_filter]
  refine Finset.prod_congr rfl fun r _ => ?_
  by_cases hr : r ∈ B.kummerInertia n
  · simp only [TameFrame.inertiaFamily, hr, ↓reduceIte, toMul_ofMul, Units.val_zpow_eq_zpow_val,
      Units.coe_map, TameFrame.kummerFactor]
    rfl
  · simp only [TameFrame.inertiaFamily, hr, ↓reduceIte, toMul_zero, map_one, one_zpow,
      Units.val_one]

end Kummer

end Langlands.Endoscopy.Weighted
