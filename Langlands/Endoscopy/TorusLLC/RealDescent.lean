import Langlands.Endoscopy.TorusLLC.RealPointPresentation

/-! # Descent of a real torus parameter to a continuous character -/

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

section Descent

variable [IsAffine T.X.left]

private theorem realDescent_exists (z : Z) : ∃ χ : RT →ₜ* ℂˣ, ∀ (m : realFixed T) (y : P),
    χ (realPresentation T hT (m, y)) =
      AnalyticDual.character ρ (z.val j) m.val * realNormCharacter T hT z y := by
  let d := (AnalyticDual.character ρ (z.val j)).comp (realFixed T).subtype
  let b := realNormCharacter T hT z
  let c : realFixed T × P →* ℂˣ := (d.comp (MonoidHom.fst _ _)) *
    (b.toMonoidHom.comp (MonoidHom.snd _ _))
  have hk : (realPresentation T hT).ker ≤ c.ker := by
    rintro ⟨m, y⟩ h
    have he := congrArg (realExtend T) (MonoidHom.mem_ker.mp h)
    rw [realPresentation_apply, map_mul, realExtend_sign, realExtend_norm, map_one] at he
    have hy : realNorm T y⁻¹ = realSign T m.val := by
      rw [map_inv, ← eq_inv_of_mul_eq_one_left he]
    have hd : b y⁻¹ = d m := realNormCharacter_of_sign T hT z m.val.toAdd m.property _ hy
    change d m * b y = 1
    rw [← hd, map_inv, inv_mul_cancel]
  obtain ⟨χ, hχ⟩ := factor_complex_character (realPresentation T hT) c hk
  let : TopologicalSpace (realFixed T) := ⊥
  let : DiscreteTopology (realFixed T) := ⟨rfl⟩
  have hc : Continuous χ := by
    apply (realPresentation_quotient T hT).continuous_iff.mpr
    rw [show (χ ∘ realPresentation T hT) = c from funext hχ]
    exact ((continuous_of_discreteTopology (f := d)).comp continuous_fst).mul
      (b.continuous.comp continuous_snd)
  exact ⟨⟨χ, hc⟩, fun m y => hχ (m, y)⟩

private def realDescent : Z →* (RT →ₜ* ℂˣ) where
  toFun z := (realDescent_exists T hT z).choose
  map_one' := by
    apply ContinuousMonoidHom.ext
    intro x
    obtain ⟨⟨m, y⟩, rfl⟩ := realPresentation_surjective T hT x
    rw [(realDescent_exists T hT 1).choose_spec, map_one]
    exact mul_one (1 : ℂˣ)
  map_mul' z w := by
    apply ContinuousMonoidHom.ext
    intro x
    obtain ⟨⟨m, y⟩, rfl⟩ := realPresentation_surjective T hT x
    rw [ContinuousMonoidHom.mul_apply, (realDescent_exists T hT (z * w)).choose_spec,
      (realDescent_exists T hT z).choose_spec, (realDescent_exists T hT w).choose_spec,
      map_mul, ContinuousMonoidHom.mul_apply]
    exact mul_mul_mul_comm _ _ _ _

end Descent

/-- The real torus correspondence, determined by the value at `j` on signs
and the restriction to the complex Weil group on norms. -/
def realCorrespondence : Correspondence q := fun T hT => by
  let := hT.isConnectedReductive_of_fieldSplitting.isAffineHom
  let := isAffine_of_isAffineHom T.toGrp.X.hom
  exact realDescent T hT

section Formulas

variable [IsAffine T.X.left]

theorem realCorrespondence_apply (z : Z) (m : realFixed T) (y : P) :
    realCorrespondence T hT z (realPresentation T hT (m, y)) =
      AnalyticDual.character ρ (z.val j) m.val * realNormCharacter T hT z y :=
  (realDescent_exists T hT z).choose_spec m y

theorem realCorrespondence_sign (z : Z) (m : realFixed T) :
    realCorrespondence T hT z (realPointSign T hT m) = AnalyticDual.character ρ (z.val j) m.val := by
  simpa only [realPresentation_apply, map_one, mul_one] using realCorrespondence_apply T hT z m 1

theorem realCorrespondence_norm (z : Z) (y : P) :
    realCorrespondence T hT z (realPointNorm T y) = realNormCharacter T hT z y := by
  simpa only [realPresentation_apply, map_one, Subgroup.coe_one, one_mul] using
    realCorrespondence_apply T hT z 1 y

include hT in
theorem real_character_ext {χ ψ : RT →ₜ* ℂˣ}
    (hs : ∀ m, χ (realPointSign T hT m) = ψ (realPointSign T hT m))
    (hn : ∀ y, χ (realPointNorm T y) = ψ (realPointNorm T y)) : χ = ψ := by
  apply ContinuousMonoidHom.ext
  intro x
  obtain ⟨⟨m, y⟩, rfl⟩ := realPresentation_surjective T hT x
  rw [realPresentation_apply, map_mul, map_mul, hs, hn]

theorem realCorrespondence_eq_iff (z z' : Z) :
    realCorrespondence T hT z = realCorrespondence T hT z' ↔
      ∃ a : AnalyticDual ρ, ∀ w, z'.val w = a * z.val w * (q w • a⁻¹) := by
  rw [real_class_eq_iff, ← realNormCharacter_eq_iff T hT]
  constructor
  · intro he
    constructor
    · apply ContinuousMonoidHom.ext
      intro y
      rw [← realCorrespondence_norm, ← realCorrespondence_norm, he]
    · intro m hm
      have h := DFunLike.congr_fun he (realPointSign T hT ⟨ofAdd m, hm⟩)
      rw [realCorrespondence_sign, realCorrespondence_sign] at h
      exact h
  · rintro ⟨hn, hs⟩
    apply real_character_ext T hT
    · intro m
      rw [realCorrespondence_sign, realCorrespondence_sign]
      exact hs m.val.toAdd m.property
    · intro y
      rw [realCorrespondence_norm, realCorrespondence_norm, hn]

theorem realCorrespondence_unitary_iff (z : Z) : IsBoundedCochain z.val ↔
    ∀ x, ‖(realCorrespondence T hT z x : ℂ)‖ = 1 := by
  rw [realNormCharacter_unitary_iff T hT]
  constructor
  · intro h x
    obtain ⟨⟨m, y⟩, rfl⟩ := realPresentation_surjective T hT x
    have hs : realPointSign T hT m ^ 2 = 1 := by
      apply realExtend_injective T
      rw [map_pow, realExtend_sign, realSign_sq, map_one]
    rw [realPresentation_apply, map_mul, realCorrespondence_norm, Units.val_mul, norm_mul,
      h y, mul_one]
    have he : (realCorrespondence T hT z (realPointSign T hT m) : ℂ) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← map_pow, hs, map_one, Units.val_one]
    rcases sq_eq_one_iff.mp he with e | e <;> rw [e] <;> simp
  · intro h y
    rw [← realCorrespondence_norm]
    exact h _

end Formulas

end Langlands.Endoscopy.TorusLLC
