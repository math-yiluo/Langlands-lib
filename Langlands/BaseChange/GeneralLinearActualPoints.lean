import Langlands.BaseChange.GeneralLinearSchwartzWeightsCartan
import Langlands.Group.GL.AlgebraicPointTopology
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalWeights
import Langlands.GroupScheme.Rational.GeneralLinearCharacterAdapters
import Langlands.GroupScheme.Reductive.GeneralLinearIsConnectedReductiveProof
import Langlands.Representation.Plancherel.RationalCharacterValuation
import Langlands.JacquetLanglands.EssentiallySquareIntegrable

/-! # Actual rational points of `GL_N` and the matrix group -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.BaseChange.GeneralLinearActual

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (N : ℕ)

/-- The general linear group scheme over `Spec F`. -/
abbrev G : GroupScheme (Spec (CommRingCat.of F)) :=
  GroupScheme.GeneralLinear.groupScheme (Fin N) (CommRingCat.of F)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem isAffine_G : IsAffine (G F N).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin N) (CommRingCat.of F)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem isConnectedReductive_G : IsConnectedReductive (G F N) :=
  GroupScheme.GeneralLinear.isConnectedReductiveStatement F (Fin N)

attribute [local instance] isAffine_G

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem isAffineHom_G : IsAffineHom (G F N).X.hom := (isConnectedReductive_G F N).isAffineHom

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem locallyOfFiniteType_G : LocallyOfFiniteType (G F N).X.hom :=
  have := IsConnectedReductive.smooth (isConnectedReductive_G F N)
  inferInstance

@[instance_reducible]
def topology_G : TopologicalSpace (rationalPoints (G F N)) := rationalPointTopology F (G F N).X

attribute [local instance] isAffineHom_G locallyOfFiniteType_G topology_G

theorem isTopologicalGroup_G : IsTopologicalGroup (rationalPoints (G F N)) :=
  rationalPoint_isTopologicalGroup F (G F N)

theorem locallyCompactSpace_G : LocallyCompactSpace (rationalPoints (G F N)) :=
  rationalPoint_locallyCompactSpace F (G F N)

/-- The rational points of the group scheme are the matrix group. -/
def e : rationalPoints (G F N) ≃ₜ* GeneralLinear N F :=
  GroupScheme.GeneralLinear.rationalPointsContinuousMulEquiv N F

theorem e_apply (g : rationalPoints (G F N)) :
    e F N g = GroupScheme.GeneralLinear.rationalPointsEquiv N (CommRingCat.of F) g := rfl

/-- The standard matrix representation of `GL_N`. -/
abbrev ρ : MatrixRepresentation (G F N) (Fin N) := 𝟙 _

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem isClosedSubgroup_ρ : IsClosedSubgroup (ρ F N) := IsClosedSubgroup.of_iso (Iso.refl _)

theorem rationalMatrix_ρ (g : rationalPoints (G F N)) : (ρ F N).rationalMatrix g = e F N g := by
  apply Units.ext
  ext i j
  rw [MatrixRepresentation.rationalMatrix_apply_apply, e_apply,
    GroupScheme.GeneralLinear.rationalPointsEquiv_apply_apply]
  rfl

variable {F N}

theorem entryNorm_eq_height_entryNorm [Nonempty (Fin N)] (A : Matrix (Fin N) (Fin N) F) :
    entryNorm F N A =
      letI := (LocalField.residueNormalizedAbsoluteValue F).toNormedField
      HarishChandraSchwartz.entryNorm A := by
  let := (LocalField.residueNormalizedAbsoluteValue F).toNormedField
  refine le_antisymm (entryNorm_le (HarishChandraSchwartz.entryNorm_nonneg A) fun i j =>
    HarishChandraSchwartz.norm_le_entryNorm A i j) ?_
  exact HarishChandraSchwartz.entryNorm_le fun i j => le_entryNorm A i j

/-- The actual height of the standard representation is the matrix height. -/
theorem rationalHeight_ρ [Nonempty (Fin N)] (g : rationalPoints (G F N)) :
    HarishChandraSchwartz.rationalHeight (F := F) (ρ F N) g = matrixHeight F N (e F N g) := by
  rw [HarishChandraSchwartz.rationalHeight, matrixHeight,
    MatrixRepresentation.rationalMatrixNorm, rationalMatrix_ρ]
  unfold HarishChandraSchwartz.glNorm
  rw [← entryNorm_eq_height_entryNorm, ← entryNorm_eq_height_entryNorm]

/-- The actual determinant character on rational points is the determinant of the matrix. -/
theorem rationalCharacterEval_determinant (g : rationalPoints (G F N)) :
    (GroupScheme.rationalCharacterEval
        (GroupScheme.GeneralLinear.determinantCharacter (Fin N) (CommRingCat.of F)) g : F) =
      ((e F N g : Matrix (Fin N) (Fin N) F)).det := by
  rw [GroupScheme.rationalCharacterEval_val,
    GroupScheme.GeneralLinear.characterEval_determinantCharacter, e_apply]
  change _ = ((GroupScheme.GeneralLinear.glRingEquiv
    (GroupScheme.GeneralLinear.globalSectionsEquiv (CommRingCat.of F))
      (GroupScheme.GeneralLinear.pointsEquiv (Fin N) (CommRingCat.of F) _ g) :
        Matrix (Fin N) (Fin N) F)).det
  rw [GroupScheme.GeneralLinear.glRingEquiv_eq_map]
  change _ = (RingHom.mapMatrix _ _).det
  rw [← RingHom.map_det]
  rfl

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem rationalCharacterEval_zsmul (m : ℤ)
    (χ : GroupScheme.rationalCharacters (G F N)) (g : rationalPoints (G F N)) :
    GroupScheme.rationalCharacterEval (m • χ) g = GroupScheme.rationalCharacterEval χ g ^ m := by
  have h := congrArg (fun φ : Additive (rationalPoints (G F N) →* Fˣ) => φ.toMul g)
    (map_zsmul (GroupScheme.rationalCharacterEvalHom (G := G F N)) m χ)
  simp only [toMul_zsmul, GroupScheme.rationalCharacterEvalHom_apply] at h
  rw [h]
  rfl

theorem determinantNorm_e (g : rationalPoints (G F N)) :
    JacquetLanglands.determinantNorm F N (e F N g) =
      Plancherel.fieldNormUnits F (GroupScheme.rationalCharacterEval
        (GroupScheme.GeneralLinear.determinantCharacter (Fin N) (CommRingCat.of F)) g) := by
  apply Units.ext
  apply NNReal.eq
  rw [JacquetLanglands.determinantNorm_coe, Plancherel.fieldNormUnits_val,
    rationalCharacterEval_determinant]
  rfl

/-- `G¹` is the kernel of `|det|`. -/
theorem mem_rationalCommonNormKernel_iff (g : rationalPoints (G F N)) :
    g ∈ Plancherel.rationalCommonNormKernel (G F N) ↔
      JacquetLanglands.determinantNorm F N (e F N g) = 1 := by
  rw [Plancherel.mem_rationalCommonNormKernel, determinantNorm_e]
  constructor
  · intro h
    exact h _
  · intro h χ
    obtain ⟨m, rfl⟩ := GroupScheme.GeneralLinear.rationalCharacter_eq_zsmul_determinant χ
    rw [rationalCharacterEval_zsmul, map_zpow, h, one_zpow]

end Langlands.BaseChange.GeneralLinearActual
