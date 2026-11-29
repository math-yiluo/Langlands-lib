import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalModulusDeterminant
import Langlands.HarmonicAnalysis.UnitConjugation.SliceRegularSet
import Langlands.Representation.Plancherel.FieldUnitsTopologyProof

/-! # Discriminant factorization on a semisimple slice -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function Polynomial
open scoped NNReal

variable {F A : Type*} [Field F] [Ring A] [Algebra F A] [FiniteDimensional F A]

local notation "C(" F "," S ")" => Subalgebra.centralizer F {S}
local notation "W(" F "," S ")" => LinearMap.range (adjointEndomorphism F S)

/-- The extra factor in the ambient discriminant is the constant coefficient of the adjoint
characteristic polynomial on the complementary image of the semisimple adjoint. -/
def SliceDiscriminantFactorStatement (F A : Type*) [Field F] [Ring A] [Algebra F A]
    [FiniteDimensional F A] : Prop :=
  ∀ {S : A}, IsCompl (C(F, S)).toSubmodule (W(F, S)) → ∀ X : C(F, S),
    Injective (sliceIntertwiner X X) → (X : A) ∈ regularSet F A → X ∈ regularSet F (C(F, S)) →
    adjointEta F (X : A) = adjointEta F X * (sliceIntertwiner X X).charpoly.coeff 0

/-- The characteristic polynomial splits along the centralizer and commutator image. In
regular points on the slice the trailing coefficients give the discriminant identity. -/
theorem sliceDiscriminantFactor : SliceDiscriminantFactorStatement F A := by
  intro S hS X hX hregA hregB
  let e := (C(F, S)).toSubmodule.prodEquivOfIsCompl (W(F, S)) hS
  let f := adjointEndomorphism F X
  let g := sliceIntertwiner X X
  let T := adjointEndomorphism F (X : A)
  have hconj : e.conj (f.prodMap g) = T := by
    ext a
    obtain ⟨⟨b, w⟩, rfl⟩ := e.surjective a
    rw [LinearEquiv.conj_apply_apply, e.symm_apply_apply]
    change (f b : A) + (g w : A) = T ((b : A) + (w : A))
    rw [map_add]
    rfl
  have hpoly : T.charpoly = f.charpoly * g.charpoly := by
    rw [← hconj, LinearEquiv.charpoly_conj, LinearMap.charpoly_prodMap]
  have hg : g.charpoly.coeff 0 ≠ 0 := by
    apply ((LinearMap.not_hasEigenvalue_zero_tfae g).out 3 6).mpr
    intro w hw
    exact hX (hw.trans (map_zero g).symm)
  have hA := (mem_regularSet_iff F X.val).mp hregA
  have hB := (mem_regularSet_iff F X).mp hregB
  have hA' : T.charpoly.coeff (lieAlgebraRank F A) = T.charpoly.trailingCoeff :=
    congrArg T.charpoly.coeff hA.symm
  have hB' : f.charpoly.coeff (lieAlgebraRank F (C(F, S))) = f.charpoly.trailingCoeff :=
    congrArg f.charpoly.coeff hB.symm
  change T.charpoly.coeff (lieAlgebraRank F A) = f.charpoly.coeff (lieAlgebraRank F (C(F, S))) * _
  rw [hA', hB', hpoly, trailingCoeff_mul, trailingCoeff_eq_coeff_zero hg]

section Continuity

variable [TopologicalSpace F] [IsTopologicalDivisionRing F]
  [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A]

/-- The complementary constant coefficient varies continuously along the slice. -/
theorem continuous_sliceDiscriminantFactor (S : A) :
    Continuous (fun X : C(F, S) => (sliceIntertwiner X X).charpoly.coeff 0) := by
  classical
  let b := Module.finBasis F (W(F, S))
  let M (X : C(F, S)) := LinearMap.toMatrix b b (sliceIntertwiner X X)
  let : IsModuleTopology F (W(F, S)) := isModuleTopology_submodule _
  have hM : Continuous M := by
    apply continuous_matrix
    intro i j
    simp only [M, LinearMap.toMatrix_apply]
    apply (IsModuleTopology.continuous_of_linearMap (b.coord i)).comp
    apply Continuous.subtype_mk
    change Continuous fun X : C(F, S) => (X : A) * (b j : A) - (b j : A) * (X : A)
    exact (continuous_subtype_val.mul continuous_const).sub (continuous_const.mul continuous_subtype_val)
  have hCoeff (X : C(F, S)) : (sliceIntertwiner X X).charpoly.coeff 0 = (-M X).det := by
    rw [← LinearMap.charpoly_toMatrix _ b]
    change (M X).charpoly.coeff 0 = (-M X).det
    rw [Polynomial.coeff_zero_eq_eval_zero, Matrix.eval_charpoly]
    simp
  rw [funext hCoeff]
  exact (continuous_neg.comp hM).matrix_det

end Continuity

section LocalWeight

open LinearHaarScaling.Internal MeasureTheory

variable (F) [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The real value of the additive Haar modulus agrees with the residue-normalized
absolute value. -/
theorem absE_toReal_eq_residueNormalizedAbsoluteValue (x : F) :
    (absE x).toReal = LocalField.residueNormalizedAbsoluteValue F x := by
  by_cases hx : x = 0
  · simp [hx, absE]
  · let t := Units.mk0 x hx
    rw [show x = (t : F) from rfl, absE_units, ENNReal.coe_toReal]
    exact HarishChandraSchwartz.distribHaarChar_eq_residueNormalizedAbsoluteValue F t

/-- The square root of the absolute discriminant, used to normalize orbital integrals. -/
def adjointEtaWeight (x : A) : ℝ := Real.sqrt (absE (adjointEta F x)).toReal

theorem adjointEtaWeight_nonneg (x : A) : 0 ≤ adjointEtaWeight F x := Real.sqrt_nonneg _

/-- The change of normalization under passage from a slice to the ambient algebra. -/
theorem adjointEtaWeight_slice {S : A} (hS : IsCompl (C(F, S)).toSubmodule (W(F, S)))
    (X : C(F, S)) (hX : Injective (sliceIntertwiner X X))
    (hregA : (X : A) ∈ regularSet F A) (hregB : X ∈ regularSet F (C(F, S))) :
    adjointEtaWeight F (X : A) = adjointEtaWeight F X *
      Real.sqrt (absE ((sliceIntertwiner X X).charpoly.coeff 0)).toReal := by
  simp only [adjointEtaWeight, absE_toReal_eq_residueNormalizedAbsoluteValue,
    sliceDiscriminantFactor (F := F) (A := A) hS X hX hregA hregB, map_mul]
  exact Real.sqrt_mul ((LocalField.residueNormalizedAbsoluteValue F).nonneg _) _

variable [TopologicalSpace A] [IsTopologicalRing A] [IsModuleTopology F A]

/-- The scalar change of normalization is continuous along the slice. -/
theorem continuous_sliceDiscriminantWeight (S : A) : Continuous (fun X : C(F, S) =>
    Real.sqrt (absE ((sliceIntertwiner X X).charpoly.coeff 0)).toReal) := by
  simp only [absE_toReal_eq_residueNormalizedAbsoluteValue]
  exact Real.continuous_sqrt.comp ((Plancherel.continuous_residueNormalizedAbsoluteValue F).comp
    (continuous_sliceDiscriminantFactor S))

end LocalWeight

end Langlands.HarmonicAnalysis.UnitConjugation
