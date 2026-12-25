import Langlands.Stabilization.Spectral.CharacterSpectrum
import Langlands.TraceFormula.TwistedDiscrete.InfiniteHomSmooth

/-! # Equality of discrete blocks after a twist through the heights -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff
open Langlands.Analysis Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

universe v

section Eigenrow
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  {hs : SmoothOfRelativeDimension d G.X.hom} {X : Fin n → smoothModel F d}
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {ρ : Representation ℂ (AdelicGroupPoints F G) E} {χ : AdelicGroupPoints F G →* Circle}

local notation "I∞" => 𝓘(ℝ, smoothModel F d)
local notation "M" => InfiniteAdelicGroupPoints F G

private theorem smoothEigenrow_twist (hc : Continuous χ)
    (hχ : ∀ g ∈ normOneSubgroup F G, χ g = 1) (hX : ∀ i, NormOneDirection hs (X i))
    {y : E} {s : ℂ} (hy : SmoothEigenrow hs X ρ y s) :
    SmoothEigenrow hs X (characterTwist ρ χ) y s := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let c := fun x : M => (χ (ofInfinite F G x) : ℂ)
  have hsm : ContMDiff I∞ 𝓘(ℝ, ℂ) ∞ c := by
    let ψ := Circle.toUnits.comp (χ.comp (ofInfinite F G).toMonoidHom)
    have hψ : Continuous ψ := by
      apply Units.isEmbedding_val₀.continuous_iff.mpr
      exact continuous_subtype_val.comp (hc.comp (ofInfinite F G).continuous)
    exact Units.contMDiff_val.comp (LinearLieGroup.finiteDimensionalUnitHomSmooth
      (smoothModel F d) M ℂ Measure.haar ψ hψ)
  have horb (v : E) : ContMDiff I∞ 𝓘(ℝ, ℂ) ∞ (twistedOrbit (characterTwist ρ χ) 1 y v) := by
    have he : twistedOrbit (characterTwist ρ χ) 1 y v = c * twistedOrbit ρ 1 y v := by
      funext a
      simp only [c, twistedOrbit, Pi.mul_apply, MonoidHom.one_apply, Circle.coe_one,
        one_mul, characterTwist_apply, inner_smul_right]
    rw [he]
    have hmul : ContDiff ℝ ∞ (fun x : ℂ × ℂ => x.1 * x.2) := contDiff_fst.mul contDiff_snd
    exact hmul.contMDiff.comp (hsm.prodMk_space (hy.1 v))
  refine ⟨horb, fun v => Eq.trans ?_ (hy.2 v)⟩
  have he (a : M) (ha : ofInfinite F G a ∈ normOneSubgroup F G) :
      twistedOrbit (characterTwist ρ χ) 1 y v a = twistedOrbit ρ 1 y v a := by
    rw [twistedOrbit, twistedOrbit, characterTwist_apply, hχ _ ha, Circle.coe_one, one_smul]
  rw [ellipticValue, ellipticValue, he 1 (by rw [map_one]; exact Subgroup.one_mem _)]
  exact congrArg (_ - ·) (Finset.sum_congr rfl fun i _ =>
    orbitD_twice_eq_of_normOne (hX i) he ⟨horb v, hy.1 v⟩)

end Eigenrow

/-- The norm-one comparison preserves each eigenspace and the whole counted resolution. -/
theorem characterSpectrum : CharacterSpectrumStatement.{v} := by
  intro F _ _ G _ _ d hs E _ _ ρ χ hc hχ π
  have hd : discretePart π = discretePart ρ := by
    simp only [π, discretePart, isIrreducibleSubrepresentation_characterTwist_iff]
  have hrow {n : ℕ} (X : Fin n → smoothModel F d) (hX : ∀ i, NormOneDirection hs (X i))
      (y : E) (s : ℂ) : SmoothEigenrow hs X π y s ↔ SmoothEigenrow hs X ρ y s := by
    refine ⟨fun hy => ?_, smoothEigenrow_twist hc hχ hX⟩
    have hinv : ∀ g ∈ normOneSubgroup F G, χ⁻¹ g = 1 := by
      intro g hg
      change (χ g)⁻¹ = 1
      rw [hχ _ hg, inv_one]
    have he : characterTwist π χ⁻¹ = ρ := by
      ext g v
      change ((χ g)⁻¹ : Circle).val • ((χ g : ℂ) • ρ g v) = ρ g v
      rw [smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
    exact he ▸ smoothEigenrow_twist (χ := χ⁻¹) hc.inv hinv hX hy
  have hfix (U : OpenSubgroup (FiniteAdelicGroupPoints F G)) (hU : IsCompact (U : Set (FiniteAdelicGroupPoints F G))) :
      fixedIn π (discretePart π) (finiteLevel U : Set (AdelicGroupPoints F G)) =
      fixedIn ρ (discretePart ρ) (finiteLevel U : Set (AdelicGroupPoints F G)) := by
    rw [hd]
    ext y
    exact and_congr_right' (characterTwist_fixed_iff ρ (χ := χ) (K := finiteLevel U)
      (fun k hk => hχ k (compactSubgroup_le_normOneSubgroup F G (finiteLevel U)
        (finiteLevel_compact hU) hk)) y)
  refine ⟨hd, ?_, ?_⟩
  · intro n X hX
    refine ⟨hrow X hX, ?_⟩
    intro U hU
    have hb (s : ℂ) : discreteEigenblock hs X π U s = discreteEigenblock hs X ρ U s := by
      rw [discreteEigenblock, discreteEigenblock, hfix U hU]
      ext y
      exact and_congr_right' (hrow X hX y s)
    exact ⟨hb, fun C b => by simp only [EigenrowBound, hb]⟩
  · intro S
    let level (U : OpenSubgroup (FiniteAdelicGroupPoints F G)) (hU : IsCompact (U : Set (FiniteAdelicGroupPoints F G))) :
        FixedSpectrum hs S.X π (discretePart π) (finiteLevel U) := {
      directions := (S.level U hU).directions
      block := (S.level U hU).block
      mem := fun s y => by
        rw [(S.level U hU).mem, hfix U hU, hrow S.X (S.level U hU).directions]
      orthogonal := (S.level U hU).orthogonal
      complete := by rw [hfix U hU]; exact (S.level U hU).complete
      finite := (S.level U hU).finite
      C := (S.level U hU).C
      b := (S.level U hU).b
      counting := (S.level U hU).counting }
    exact ⟨⟨S.n, S.X, level⟩, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩

end Langlands.Stabilization.Spectral
