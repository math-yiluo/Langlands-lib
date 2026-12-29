import Langlands.Endoscopy.TorusLLC.RealDescent

/-! # Constructing a real parameter from a continuous character -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality Multiplicative
open Weil.Archimedean.RealWeil
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "Ω" => AlgebraicClosure ℝ
local notation "q" => MW.realWeilProjection
local notation "σ" => MW.realWeilProjection j

private local instance : FiniteDimensional ℝ Ω := Module.Finite.equiv realClosureEquiv.toLinearEquiv
private local instance : TopologicalSpace Ω := moduleTopology ℝ Ω
private local instance : IsModuleTopology ℝ Ω := ⟨rfl⟩
private local instance : IsTopologicalRing Ω := IsModuleTopology.isTopologicalRing ℝ Ω

variable (T : CommGroupScheme (Spec (CommRingCat.of ℝ))) (hT : IsTorus T.toGrp)

local notation "U" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap ℝ Ω)) T
local notation "Y" => cocharacterLattice U
local notation "P" => TorusPoints Ω U
local notation "RT" => TorusPoints ℝ T
local notation "ρ" => torusAction ℝ Ω T
local notation "Z" => ordinaryCocycles ρ q

section Construction

variable [IsAffine T.X.left]

/-- The pullback of a real character along the norm. -/
def realNormPullback (χ : TorusPoints ℝ T →ₜ* ℂˣ) : P →ₜ* ℂˣ :=
  χ.comp ⟨realPointNorm T, realPointNorm_continuous T hT⟩

/-- Transpose the norm pullback in cocharacter coordinates to recover the
complex restriction of a real Weil parameter. -/
def realNormParameter (χ : TorusPoints ℝ T →ₜ* ℂˣ) : ℂˣ →ₜ* AnalyticDual ρ := by
  let b := restrictCharacter U (realNormPullback T hT χ)
  let a := cocycleOfFamily ρ b
  refine { toFun := fun u => a.val (realComplexUnits.symm u)
           continuous_toFun := a.val.continuous.comp realComplexUnits.symm.continuous
           map_one' := ?_
           map_mul' := ?_ }
  · apply (AnalyticDual.character ρ).injective
    apply MonoidHom.ext
    intro m
    change (b m.toAdd).toMul (realComplexUnits.symm 1) = (1 : ℂˣ)
    rw [map_one, map_one]
  · intro u v
    apply (AnalyticDual.character ρ).injective
    apply MonoidHom.ext
    intro m
    change (b m.toAdd).toMul (realComplexUnits.symm (u * v)) =
      (b m.toAdd).toMul (realComplexUnits.symm u) * (b m.toAdd).toMul (realComplexUnits.symm v)
    rw [map_mul, map_mul]

theorem realNormParameter_apply (χ : TorusPoints ℝ T →ₜ* ℂˣ) (ν : Y) (u : Ωˣ) :
    AnalyticDual.coordinates ρ (realNormParameter T hT χ (realComplexUnits u)) ν =
      χ (realPointNorm T (cocharacterPoint U ν u)) := by
  change χ (realPointNorm T (cocharacterPoint U ν (realComplexUnits.symm (realComplexUnits u)))) = _
  rw [ContinuousMulEquiv.symm_apply_apply]

omit [IsAffine T.X.left] in
private theorem realConj_involutive (y : P) : realConj T (realConj T y) = y := by
  apply (realGeometricEquiv T).injective
  rw [realGeometricEquiv_conj, realGeometricEquiv_conj, ← GaloisPoint.conjugate_mul,
    ← map_mul, j_sq, realProjection_ofComplex, GaloisPoint.conjugate_one]

theorem realPointNorm_conj (y : P) : realPointNorm T (realConj T y) = realPointNorm T y := by
  apply realExtend_injective T
  rw [realExtend_norm, realExtend_norm, realNorm_apply, realNorm_apply, realConj_involutive,
    mul_comm]

omit [IsAffine T.X.left] in
include hT in
private theorem realConj_cocharacter_units (ν : Y) (v : Ωˣ) :
    ∃ w : Ωˣ, realComplexUnits w = star (realComplexUnits v) ∧
      realConj T (cocharacterPoint U ν v) = cocharacterPoint U (ρ σ ν) w :=
  ⟨_, realComplexUnits_conj v, realConj_cocharacter T hT ν v⟩

private theorem realNormParameter_conj (χ : TorusPoints ℝ T →ₜ* ℂˣ) (ν : Y) (v : Ωˣ) :
    AnalyticDual.coordinates ρ (realNormParameter T hT χ (star (realComplexUnits v))) (ρ σ ν) =
      AnalyticDual.coordinates ρ (realNormParameter T hT χ (realComplexUnits v)) ν := by
  obtain ⟨w, hw, he⟩ := realConj_cocharacter_units T hT ν v
  rw [← hw, realNormParameter_apply, realNormParameter_apply, ← he, realPointNorm_conj]

omit [IsAffine T.X.left] in
private theorem realNormParameter_ext (a b : AnalyticDual ρ)
    (h : ∀ ν : Y, AnalyticDual.coordinates ρ a (ρ σ ν) = AnalyticDual.coordinates ρ b ν) :
    a = σ • b := by
  apply (AnalyticDual.character ρ).injective
  apply MonoidHom.ext
  intro m
  change AnalyticDual.coordinates ρ a m.toAdd = AnalyticDual.coordinates ρ (σ • b) m.toAdd
  rw [realDual_smul, ← h, realLattice_involutive ρ]

theorem realNormParameter_star (χ : TorusPoints ℝ T →ₜ* ℂˣ) (u : ℂˣ) :
    realNormParameter T hT χ (star u) = σ • realNormParameter T hT χ u := by
  obtain ⟨v, rfl⟩ := realComplexUnits.surjective u
  apply realNormParameter_ext T
  exact fun ν => realNormParameter_conj T hT χ ν v

theorem realNormParameter_neg_one (χ : TorusPoints ℝ T →ₜ* ℂˣ) (d : AnalyticDual ρ)
    (hd : ∀ m : realFixed T, AnalyticDual.character ρ d m.val = χ (realPointSign T hT m)) :
    realNormParameter T hT χ (-1) = d * (σ • d) := by
  apply (AnalyticDual.character ρ).injective
  apply MonoidHom.ext
  intro m
  let ν := m.toAdd
  let n : realFixed T := ⟨ofAdd (ν + ρ σ ν), by
    change ρ σ (ν + ρ σ ν) = ν + ρ σ ν
    rw [map_add, realLattice_involutive ρ, add_comm]⟩
  have he : realPointNorm T (cocharacterPoint U ν (-1)) = realPointSign T hT n := by
    apply realExtend_injective T
    rw [realExtend_norm, realExtend_sign, ← realSign_apply, realNorm_sign T hT]
  change AnalyticDual.coordinates ρ (realNormParameter T hT χ (-1)) ν =
    AnalyticDual.coordinates ρ d ν * AnalyticDual.coordinates ρ (σ • d) ν
  rw [← realComplexUnits_neg_one, realNormParameter_apply, he, ← hd, realDual_smul]
  exact map_mul (AnalyticDual.character ρ d) (ofAdd ν) (ofAdd (ρ σ ν))

private theorem realParameter_exists (χ : TorusPoints ℝ T →ₜ* ℂˣ) : ∃ z : Z, realCorrespondence T hT z = χ := by
  obtain ⟨δ, hδ⟩ := Langlands.Topology.exists_complex_character_extension
    (realFixed T).subtype Subtype.val_injective (χ.toMonoidHom.comp (realPointSign T hT))
  let d := (AnalyticDual.character ρ).symm δ
  have hd (m : realFixed T) : AnalyticDual.character ρ d m.val = χ (realPointSign T hT m) :=
    DFunLike.congr_fun hδ m
  let b := realNormParameter T hT χ
  have hb := realNormParameter_star T hT χ
  have he := realNormParameter_neg_one T hT χ d hd
  let z := realCocycle ρ b d hb he
  have hz : realNormCharacter T hT z = realNormPullback T hT χ := by
    apply split_character_ext U (real_split T hT)
    intro ν u
    rw [realNormCharacter_apply, show realRestriction ρ z (realComplexUnits u) = b (realComplexUnits u)
      from realCocycle_ofComplex ρ b d hb he _]
    exact realNormParameter_apply T hT χ ν u
  refine ⟨z, real_character_ext T hT ?_ ?_⟩
  · intro m
    rw [realCorrespondence_sign, show z.val j = d from realCocycle_j ρ b d hb he, hd]
  · intro y
    rw [realCorrespondence_norm, hz]
    rfl

end Construction

theorem realCorrespondence_surjective : Function.Surjective (realCorrespondence T hT) := by
  let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom T.toGrp.X.hom
  exact realParameter_exists T hT

theorem realCorrespondence_ordinary : IsOrdinaryTorusLLC ρ q (realCorrespondence T hT) := by
  let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom T.toGrp.X.hom
  exact ⟨realCorrespondence_surjective T hT, realCorrespondence_eq_iff T hT,
    realCorrespondence_unitary_iff T hT⟩

end Langlands.Endoscopy.TorusLLC
