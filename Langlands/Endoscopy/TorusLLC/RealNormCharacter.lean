import Langlands.Endoscopy.TorusLLC.RealSigns
import Langlands.Endoscopy.TorusLLC.TrivialProjection

/-! # The character of complex points attached to a real parameter -/

noncomputable section

namespace Langlands.Endoscopy.TorusLLC

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Cover LocalDuality Multiplicative
open Weil.Archimedean.RealWeil
open scoped _root_.CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

local notation "Ω" => AlgebraicClosure ℝ
local notation "Γ" => Gal(Ω/ℝ)
local notation "q" => MW.realWeilProjection
local notation "σ" => MW.realWeilProjection j

local instance : FiniteDimensional ℝ Ω := Module.Finite.equiv realClosureEquiv.toLinearEquiv
local instance : TopologicalSpace Ω := moduleTopology ℝ Ω
local instance : IsModuleTopology ℝ Ω := ⟨rfl⟩
local instance : IsTopologicalRing Ω := IsModuleTopology.isTopologicalRing ℝ Ω

/-- The complex unit coordinate on the algebraic closure used by the real projection. -/
def realComplexUnits : Ωˣ ≃ₜ* ℂˣ where
  toMulEquiv := Units.mapEquiv realClosureEquiv.symm.toMulEquiv
  continuous_toFun := Units.continuous_map (f := realClosureEquiv.symm.toMonoidHom)
    (IsModuleTopology.continuous_of_linearMap realClosureEquiv.symm.toLinearMap)
  continuous_invFun := by
    let : IsModuleTopology ℝ ℂ := by apply isModuleTopologyOfFiniteDimensional
    exact Units.continuous_map (f := realClosureEquiv.toMonoidHom)
      (IsModuleTopology.continuous_of_linearMap realClosureEquiv.toLinearMap)

theorem realComplexUnits_conj (u : Ωˣ) :
    realComplexUnits (Units.map (σ).toMonoidHom u) = star (realComplexUnits u) := by
  apply Units.ext
  rw [realWeilProjection_apply, toGalois_j]
  change realClosureEquiv.symm (realClosureEquiv (star (realClosureEquiv.symm (u : Ω)))) = _
  rw [AlgEquiv.symm_apply_apply]
  rfl

theorem realComplexUnits_neg_one : realComplexUnits (-1) = -1 := by
  apply Units.ext
  change realClosureEquiv.symm (-1) = -1
  simp

variable (T : CommGroupScheme (Spec (CommRingCat.of ℝ))) (hT : IsTorus T.toGrp)

local notation "U" => Functor.obj (CommGroupScheme.baseChange (algebraBaseMap ℝ Ω)) T
local notation "Y" => cocharacterLattice U
local notation "P" => TorusPoints Ω U
local notation "ρ" => torusAction ℝ Ω T
local notation "Z" => ordinaryCocycles ρ q

/-- Restriction in the scalar coordinates of the splitting field. -/
def realSplitRestriction : Z →* ordinaryCocycles ρ (1 : Ωˣ →ₜ* Γ) where
  toFun z := ⟨⟨fun u => realRestriction ρ z (realComplexUnits u),
    (realRestriction ρ z).continuous.comp realComplexUnits.continuous⟩, by
      intro u v
      change realRestriction ρ z (realComplexUnits (u * v)) =
        realRestriction ρ z (realComplexUnits u) * ((1 : Γ) • realRestriction ρ z (realComplexUnits v))
      rw [map_mul, map_mul, one_smul]⟩
  map_mul' _ _ := rfl
  map_one' := rfl

/-- The character on complex points obtained by restricting to the complex Weil group. -/
def realNormCharacter : Z →* (P →ₜ* ℂˣ) :=
  (trivialCorrespondence ρ U (real_split T hT) (AddEquiv.refl Y)).comp (realSplitRestriction T)

theorem realNormCharacter_apply (z : ordinaryCocycles ρ q) (ν : Y) (u : Ωˣ) :
    realNormCharacter T hT z (cocharacterPoint U ν u) =
      AnalyticDual.coordinates ρ (realRestriction ρ z (realComplexUnits u)) ν :=
  trivialCorrespondence_apply ρ U (real_split T hT) (AddEquiv.refl Y)
    (realSplitRestriction T z) ν u

theorem realNormCharacter_eq_iff (z : ordinaryCocycles ρ q) (z' : Z) : realNormCharacter T hT z = realNormCharacter T hT z' ↔
    realRestriction ρ z = realRestriction ρ z' := by
  have eq (a : Z) (u : Ωˣ) : (realSplitRestriction T a).val u =
      realRestriction ρ a (realComplexUnits u) := rfl
  change trivialCorrespondence ρ U _ _ (realSplitRestriction T z) =
    trivialCorrespondence ρ U _ _ (realSplitRestriction T z') ↔ _
  rw [(trivialCorrespondence_injective ρ U (real_split T hT) (AddEquiv.refl Y)).eq_iff]
  constructor
  · intro h
    apply ContinuousMonoidHom.ext
    intro u
    obtain ⟨v, rfl⟩ := realComplexUnits.surjective u
    rw [← eq, ← eq, h]
  · intro h
    exact Subtype.ext (ContinuousMap.ext fun u => by rw [eq, eq, h])

theorem realNormCharacter_unitary_iff (z : ordinaryCocycles ρ q) : IsBoundedCochain z.val ↔
    ∀ y, ‖(realNormCharacter T hT z y : ℂ)‖ = 1 := by
  have h := (trivialCorrespondence_ordinary ρ U (real_split T hT) (AddEquiv.refl Y)).2.2
    (realSplitRestriction T z)
  refine Iff.trans ?_ h
  rw [realBounded_iff]
  constructor
  · rintro ⟨C, hc, hu⟩
    exact ⟨C, hc, fun u => hu (realComplexUnits u)⟩
  · rintro ⟨C, hc, hu⟩
    refine ⟨C, hc, fun u => ?_⟩
    obtain ⟨v, rfl⟩ := realComplexUnits.surjective u
    exact hu v

theorem realNormCharacter_conj (z : ordinaryCocycles ρ q) (y : P) :
    realNormCharacter T hT z (realConj T y) = realNormCharacter T hT z y := by
  obtain ⟨I, _, ν, p, hp⟩ := split_points_prod U (real_split T hT)
  rw [hp y, map_prod, map_prod, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [realConj_cocharacter T hT, realNormCharacter_apply, realNormCharacter_apply,
    realComplexUnits_conj, realRestriction_star, realDual_smul, realLattice_involutive ρ]

theorem realNormCharacter_sign (z : ordinaryCocycles ρ q) (ν : Y) :
    realNormCharacter T hT z (realSign T (ofAdd ν)) =
      AnalyticDual.character ρ (z.val j) (ofAdd (ν + ρ σ ν)) := by
  rw [realSign_apply, realNormCharacter_apply, realComplexUnits_neg_one, realRestriction_neg_one,
    map_mul, Pi.mul_apply, realDual_smul, ofAdd_add, map_mul]
  rfl

include hT in
theorem realGeometric_square (y : P) : ∃ w : P, w ^ 2 = y := by
  obtain ⟨I, _, ν, p, hp⟩ := split_points_prod U (real_split T hT)
  have h (u : Ωˣ) : ∃ v : Ωˣ, v ^ 2 = u := by
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (u : Ω) zero_lt_two
    have hn : x ≠ 0 := fun e => u.ne_zero (by simpa [e] using hx.symm)
    exact ⟨Units.mk0 x hn, Units.ext hx⟩
  choose v hv using h
  refine ⟨∏ i, cocharacterPoint U (ν i) (v (p i y)), ?_⟩
  rw [← Finset.prod_pow]
  exact (Finset.prod_congr rfl fun i _ => by rw [← map_pow, hv]).trans (hp y).symm

/-- The restricted character kills the norm kernel. -/
theorem realNormCharacter_ker (z : ordinaryCocycles ρ q) (y : P) (hy : realNorm T y = 1) :
    realNormCharacter T hT z y = 1 := by
  obtain ⟨w, hw⟩ := realGeometric_square T hT y
  obtain ⟨m, hm, he⟩ := realNorm_anti_sign T hT w (by rw [← map_pow, hw, hy])
  have h : realNormCharacter T hT z (realNorm T w) = realNormCharacter T hT z y := by
    rw [realNorm_apply, map_mul, realNormCharacter_conj, ← pow_two, ← map_pow, hw]
  rw [← h, he, realNormCharacter_sign, hm, add_neg_cancel, ofAdd_zero, map_one]

/-- Compatibility between the norm and sign formulas on their intersection. -/
theorem realNormCharacter_of_sign (z : ordinaryCocycles ρ q) (ν : Y) (hν : ρ σ ν = ν) (y : P)
    (hy : realNorm T y = realSign T (ofAdd ν)) :
    realNormCharacter T hT z y = AnalyticDual.character ρ (z.val j) (ofAdd ν) := by
  obtain ⟨v, hv⟩ := realSign_norm_lift T hT ν hν y hy
  have hk := realNormCharacter_ker T hT z (y / realSign T (ofAdd v)) (by
    rw [map_div, realNorm_sign T hT, ← hv, hy, div_self'])
  rw [map_div, div_eq_one, realNormCharacter_sign, ← hv] at hk
  exact hk

end Langlands.Endoscopy.TorusLLC
