import Langlands.Representation.Archimedean.RankOneMiddleAverage
import Langlands.Shimura.Unitary.HarrisScalarPolynomialCoinduction
import Langlands.Shimura.Unitary.HarrisWittCompactUnits
import Langlands.Shimura.Unitary.HarrisWittLeviBlocks

/-! # Coefficients of the Harris polynomial model -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.BGChase
open Langlands.Archimedean.RankOneMatrixCoefficient Langlands.Archimedean.UnitaryFirstBlock
open Langlands.Algebra.RankOneMatrix MeasureTheory
open scoped Matrix TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u

variable {I : Type*} [DecidableEq I] (d : I) (r : ℕ)
variable {E : Type u} [AddCommGroup E] [Module ℂ E]

local notation "D" => Fin (r + 2)
local notation "a" => (0 : D)
local notation "b" => Fin.last (r + 1)
local notation "J" => Fin (r + 1)
local notation "K" => Matrix.unitaryGroup J ℂ
local notation "M" => Matrix.unitaryGroup (Fin r) ℂ
local notation "𝔤" => HarrisLieAlgebra (r + 2) I
local notation "𝔩" => harrisWittLevi d r
local notation "N" => harrisWittPositive d r
local notation "𝔪" => Matrix (Fin r) (Fin r) ℂ

/-- Finite-dimensional coefficients for a realised Harris inducing
representation, with scalar correction and a middle-equivariant section. -/
structure HarrisPolynomialCoefficient
    (σ : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ E) (τ : Representation ℂ M E) where
  Space : Type u
  [addCommGroup : AddCommGroup Space]
  [module : Module ℂ Space]
  [finiteDimensional : FiniteDimensional ℂ Space]
  lie : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ Space
  compact : Representation ℂ K Space
  compact_continuous (v : Space) (ℓ : Space →ₗ[ℂ] ℂ) :
    Continuous fun k => ℓ (compact k v)
  compact_differential :
    HasUnitaryMatrixDifferential compact (lie.comp (harrisPositiveCompactLie d r)).toLinearMap
  parameter : Bool → ℂ
  project : Space →ₗ[ℂ] E
  project_levi (X : 𝔩) (v : Space) :
    harrisWittScalarParameter d r parameter X • project v + project (lie X v) = σ X (project v)
  project_positive (X : N) (v : Space) : project (lie X v) = 0
  sectionMap : E →ₗ[ℂ] Space
  project_section (v : E) : project (sectionMap v) = v
  section_compact (m : M) (v : E) :
    sectionMap (τ m v) = compact (firstUnitary m) (sectionMap v)

attribute [instance] HarrisPolynomialCoefficient.addCommGroup HarrisPolynomialCoefficient.module
  HarrisPolynomialCoefficient.finiteDimensional

variable [FiniteDimensional ℂ E]

private theorem harrisWittScalarParameter_middle (parameter : Bool → ℂ) (X : 𝔪) :
    harrisWittScalarParameter d r parameter (harrisMiddleLie d r X) = 0 := by
  rw [harrisWittScalarParameter, harrisWittProjection_harrisMiddleLie]
  have h0 : harrisMiddleBlock r X 0 a a = 0 := by
    change harrisPositiveBlock r (firstBlock X 0) 0 (0 : J).castSucc (0 : J).castSucc = 0
    rw [harrisPositiveBlock_castSucc, firstBlock_zero_zero]
  have hb : harrisMiddleBlock r X 0 b b = 0 := harrisPositiveBlock_last _ _ _
  rw [h0, hb, mul_zero, mul_zero, sub_zero]

private theorem compact_commutes_outside_levi
    (σ : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ E) (τ : Representation ℂ M E)
    (hd : HasUnitaryMatrixDifferential τ (σ.comp (harrisMiddleLie d r)).toLinearMap)
    (X : 𝔤) (m : M) (v : E) :
    τ m (σ (harrisOutsideLevi d r X) v) = σ (harrisOutsideLevi d r X) (τ m v) := by
  let T := σ (harrisOutsideLevi d r X)
  have hT (Y : 𝔪) (w : E) : T (σ (harrisMiddleLie d r Y) w) = σ (harrisMiddleLie d r Y) (T w) := by
    have hc : T * σ (harrisMiddleLie d r Y) = σ (harrisMiddleLie d r Y) * T := by
      apply sub_eq_zero.mp
      change ⁅σ (harrisOutsideLevi d r X), σ (harrisMiddleLie d r Y)⁆ = 0
      rw [← σ.map_lie, outside_lie_middle_eq_zero, map_zero]
    exact congrArg (fun S : Module.End ℂ E => S w) hc
  exact (unitary_intertwines_of_differentials hd hd T hT m v).symm

omit [FiniteDimensional ℂ E] in
private theorem harrisWittLevi_action_blocks
    (σ : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ E) (c₀ c₁ : ℂ)
    (h₀ : ∀ v, σ (harrisWittLine d r false) v = c₀ • v)
    (h₁ : ∀ v, σ (harrisWittLine d r true) v = c₁ • v)
    (X : 𝔩) (v : E) :
    σ X v = σ (harrisOutsideLevi d r X) v +
      σ (harrisMiddleLie d r (middleSubmatrix r (harrisWittProjection d r X))) v +
      (c₀ * harrisWittProjection d r X a a + c₁ * harrisWittProjection d r X b b) • v := by
  have h := congrArg (fun Y : 𝔩 => σ Y v) (harrisWittLevi_eq_blocks d r X)
  rw [h]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, h₀, h₁,
    smul_smul, add_smul]
  rw [mul_comm (harrisWittProjection d r X a a) c₀, mul_comm (harrisWittProjection d r X b b) c₁]
  abel

/-- Every finite-dimensional simple Levi representation supplied with its
realised middle compact action has a finite-dimensional coefficient model. -/
theorem exists_harrisPolynomialCoefficient
    (σ : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ E) (hσ : IsIrreducibleLieRepresentation σ)
    (τ : Representation ℂ M E)
    (hc : ∀ (v : E) (ℓ : E →ₗ[ℂ] ℂ), Continuous fun k => ℓ (τ k v))
    (hd : HasUnitaryMatrixDifferential τ (σ.comp (harrisMiddleLie d r)).toLinearMap) :
    Nonempty (HarrisPolynomialCoefficient d r σ τ) := by
  let : Nontrivial E := hσ.1
  let : NormedAddCommGroup E := coordinateNormedAddCommGroup E
  let : NormedSpace ℂ E := coordinateNormedSpace E
  obtain ⟨A, Q, hQ, hQmid, hQother⟩ :=
    exists_averaged_middle_intertwiner τ (σ.comp (harrisMiddleLie d r)) hc hd
  obtain ⟨c₀, h₀⟩ := exists_harrisWittLine_scalar d r σ hσ false
  obtain ⟨c₁, h₁⟩ := exists_harrisWittLine_scalar d r σ hσ true
  let F := A.ambient.Space ⊗[ℂ] E
  let π := tensorLie (A.ambient.lie.comp (harrisWittProjection d r)) (σ.comp (harrisOutsideLevi d r))
  let ρ := Representation.tprod (A.ambient.group.comp (harrisWittCompactUnits r))
    (Representation.trivial ℂ K E)
  let p : F →ₗ[ℂ] E := Q.comp (TensorProduct.map A.project LinearMap.id)
  let parameter : Bool → ℂ := fun last =>
    if last then c₁ - A.lineWeight.2 else A.lineWeight.1 - c₀
  have hnonzero : p ≠ 0 := by
    intro hp
    apply hQ
    apply LinearMap.ext
    intro z
    obtain ⟨v, rfl⟩ := TensorProduct.map_surjective (g' := (LinearMap.id : E →ₗ[ℂ] E)) A.surjective_project
      (Function.surjective_id (α := E)) z
    exact LinearMap.congr_fun hp v
  have hpLevi (X : 𝔩) (v : F) :
      harrisWittScalarParameter d r parameter X • p v + p (π X v) = σ X (p v) := by
    induction v using TensorProduct.inductionOn with
    | tmul w e =>
      let Z := harrisWittProjection d r X
      have hA := A.levi Z ((mem_harrisWittLevi d r X).mp X.2) w
      have hX := harrisWittLevi_action_blocks d r σ c₀ c₁ h₀ h₁ X (Q (A.project w ⊗ₜ[ℂ] e))
      have hP (w : A.ambient.Space) (e : E) : p (w ⊗ₜ[ℂ] e) = Q (A.project w ⊗ₜ[ℂ] e) := rfl
      change harrisWittScalarParameter d r parameter X • p (w ⊗ₜ[ℂ] e) +
        p (A.ambient.lie Z w ⊗ₜ[ℂ] e + w ⊗ₜ[ℂ] σ (harrisOutsideLevi d r X) e) =
          σ X (p (w ⊗ₜ[ℂ] e))
      simp only [map_add, hP]
      rw [hA, TensorProduct.add_tmul, map_add,
        ← TensorProduct.smul_tmul', map_smul, hQmid, hQother _
          (compact_commutes_outside_levi d r σ τ hd X), hX]
      have heq : harrisWittScalarParameter d r parameter X + lineScalar r A.lineWeight Z =
          c₀ * harrisWittProjection d r X a a + c₁ * harrisWittProjection d r X b b := by
        change (c₁ - A.lineWeight.2) * Z b b - (A.lineWeight.1 - c₀) * Z a a + _ = _
        rw [lineScalar]
        ring
      rw [← heq, add_smul]
      simp only [LieHom.comp_apply, Z]
      abel
    | add z z' hz hz' =>
      simp only [map_add, smul_add, ← hz, ← hz']
      abel
  have hpPos (X : N) (v : F) : p (π X v) = 0 := by
    obtain ⟨Y, hY, heq⟩ := X.2
    rw [← heq]
    induction v using TensorProduct.inductionOn with
    | tmul w e =>
      change p (A.ambient.lie (harrisWittProjection d r (harrisWittLie d r Y)) w ⊗ₜ[ℂ] e +
        w ⊗ₜ[ℂ] σ (harrisOutsideLevi d r (harrisWittLie d r Y)) e) = 0
      simp only [harrisWittProjection_wittLie, harrisOutsideLevi_wittLie, map_zero,
        LinearMap.zero_apply, TensorProduct.tmul_zero, add_zero]
      change Q (A.project (A.ambient.lie Y w) ⊗ₜ[ℂ] e) = 0
      rw [A.positive Y hY, TensorProduct.zero_tmul, map_zero]
    | add z z' hz hz' =>
      change p (π (harrisWittLie d r Y) (z + z')) = 0
      change p (π (harrisWittLie d r Y) z) = 0 at hz
      change p (π (harrisWittLie d r Y) z') = 0 at hz'
      simp only [map_add, hz, hz', add_zero]
  have hsurj : Function.Surjective p := by
    apply LinearMap.range_eq_top.mp
    refine (hσ.2 p.range ?_).resolve_left (fun h => hnonzero (LinearMap.range_eq_bot.mp h))
    rintro X _ ⟨v, rfl⟩
    exact ⟨harrisWittScalarParameter d r parameter X • v + π X v,
      by rw [map_add, map_smul, hpLevi]⟩
  have hρc (v : F) (ℓ : F →ₗ[ℂ] ℂ) : Continuous fun k => ℓ (ρ k v) :=
    continuous_coeff_tprod _ _ (fun v ℓ => (A.ambient.continuous_coeff v ℓ).comp
      (continuous_harrisWittCompactUnits r))
      (fun z f => by simpa only [Representation.trivial_apply] using
        (continuous_const : Continuous fun _ : K => f z)) v ℓ
  have hρd : HasUnitaryMatrixDifferential ρ (π.comp (harrisPositiveCompactLie d r)).toLinearMap := by
    let π₁ := (A.ambient.lie.comp (harrisWittProjection d r)).comp (harrisPositiveCompactLie d r)
    let π₂ := (σ.comp (harrisOutsideLevi d r)).comp (harrisPositiveCompactLie d r)
    have hπ₂ : π₂ = 0 := by
      ext X v
      change σ (harrisOutsideLevi d r (harrisPositiveCompactLie d r X)) v = 0
      simp
    change HasUnitaryMatrixDifferential ρ (tensorLie π₁ π₂).toLinearMap
    rw [hπ₂]
    exact (harrisWittCompactUnits_hasDifferential d r A.ambient).tprod trivial_hasUnitaryMatrixDifferential
  let ρM := ρ.comp firstUnitary
  have hρMd : HasUnitaryMatrixDifferential ρM (π.comp
      ((harrisPositiveCompactLie d r).comp firstBlockLie)).toLinearMap := by
    intro γ X hX hγ0 hγ v ℓ
    have hskew : star (firstBlockLie X) = -firstBlockLie X := by
      rw [firstBlockLie_apply, firstBlock_star, hX, star_zero, ← firstBlockLie_apply, map_neg]
      rfl
    exact hρd (fun t => firstUnitary (γ t)) (firstBlockLie X) hskew
      (by rw [hγ0, map_one]) (hasDerivAt_firstUnitary γ X hγ) v ℓ
  have hpeq (m : M) (v : F) : p (ρM m v) = τ m (p v) := by
    apply unitary_intertwines_of_differentials hρMd hd
    intro X w
    have h := hpLevi (harrisMiddleLie d r X) w
    rw [harrisWittScalarParameter_middle, zero_smul, zero_add] at h
    exact h
  obtain ⟨j₀, hj₀⟩ := p.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  let : NormedAddCommGroup F := coordinateNormedAddCommGroup F
  let : NormedSpace ℂ F := coordinateNormedSpace F
  let μ : Measure M := unitaryProbabilityHaar
  have hρMc (v : F) (ℓ : F →ₗ[ℂ] ℂ) : Continuous fun m => ℓ (ρM m v) :=
    (hρc v ℓ).comp continuous_firstUnitary
  let j := unitaryAverage μ τ ρM hc hρMc j₀
  refine ⟨⟨F, π, ρ, hρc, hρd, parameter, p, hpLevi, hpPos, j, ?_, ?_⟩⟩
  · exact unitaryAverage_section μ ρM hρMc unitaryProbabilityHaar_univ
      p τ hpeq j₀ (LinearMap.congr_fun hj₀) hc
  · exact unitaryAverage_intertwines μ τ ρM hc hρMc j₀

end Langlands.Shimura
