import Langlands.Shimura.PEL.HarrisKottwitzCentralizerSign
import Langlands.Shimura.PEL.HarrisKottwitzCompactVolumeIndependence
import Langlands.Shimura.PEL.HarrisKottwitzOrbitalConjugacy
import Langlands.Shimura.PEL.HarrisKottwitzOrbitalDensityScaling

/-! # Independence of the stable orbital formula from the centralizer data -/

noncomputable section

open NumberField Algebra MeasureTheory MeasureTheory.Measure
open Langlands.TraceFormula
open scoped Classical BigOperators TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.KottwitzReal

universe u v w a

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)

variable {μ : Measure ↥(normOne D.rationalInvolution)} [IsHaarMeasure μ] {γ : (D.rationalInvolution.Points ℝ)}

/-- At a fixed positive scale, changing the enumeration of the stable class
or the orbital measures preserves the stable integral and integrability. -/
theorem stableOrbitalValues_eq_of_density_eq (M N : StableClassMeasures D C μ γ)
    (hscale : M.densityScale = N.densityScale) (f : G → ℂ) :
    ((∀ i, Integrable
      (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ (M.representatives i))
        (orbitalTest D (M.representatives i) f)) (M.orbital i).quotient) ↔
      ∀ j, Integrable
        (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ (N.representatives j))
          (orbitalTest D (N.representatives j) f)) (N.orbital j).quotient) ∧
      stableOrbitalIntegral D C M f = stableOrbitalIntegral D C N f := by
  have hN (i : Fin M.size) := N.exhaustive _ (M.inStableClass i)
  have hM (j : Fin N.size) := M.exhaustive _ (N.inStableClass j)
  choose k hk using hN
  choose l hl using hM
  have hlk (i : Fin M.size) : l (k i) = i := by
    by_contra h
    exact M.distinct h ((hl (k i)).trans (hk i))
  have hkl (j : Fin N.size) : k (l j) = j := by
    by_contra h
    exact N.distinct h ((hk (l j)).trans (hl j))
  let e : Fin M.size ≃ Fin N.size := ⟨k, l, hlk, hkl⟩
  have hrep (i : Fin M.size) : IsConj (M.representatives i) (N.representatives (e i)) :=
    (hk i).symm
  have horb (i : Fin M.size) :=
    orbitalValues_conj D C (M.semisimple i) (hrep i) M.densityScale_pos hscale
      (M.orbital i) (N.orbital (e i)) f
  refine ⟨⟨?_, fun h i => (horb i).1.mpr (h (e i))⟩, ?_⟩
  · intro h j
    have h' := (horb (e.symm j)).1.mp (h (e.symm j))
    rwa [e.apply_symm_apply] at h'
  · unfold stableOrbitalIntegral
    exact Fintype.sum_equiv e _ _ fun i =>
      congrArg₂ (· * ·) (centralizerSign_eq_of_isConj D C (M.semisimple i) (hrep i)) (horb i).2

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W] [FiniteDimensional L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The stable orbital comparison requires only one normalized package of
centralizer measures for each semisimple point. -/
theorem hasStableOrbitalValues_of_one_unitDensity_package {f : G → ℂ}
    (h : ∀ γ : G, IsSemisimple D C γ → ∃ M : StableClassMeasures D C μ γ,
      M.densityScale = 1 ∧
      (∀ i, Integrable
        (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ (M.representatives i))
          (orbitalTest D (M.representatives i) f)) (M.orbital i).quotient) ∧
      (¬ IsElliptic D C γ → stableOrbitalIntegral D C M f = 0) ∧
      ∀ e : IsElliptic D C γ, stableOrbitalIntegral D C M f =
        compactFormSign D C γ * LinearMap.trace ℂ (ℂ ⊗[L] W)
            (D.coefficientRepresentation ρ γ) /
          (((M.compactForm e).measure Set.univ).toReal : ℂ)) :
    HasStableOrbitalValues D C ρ μ f := by
  apply hasStableOrbitalValues_of_unitDensity D C ρ
  intro γ hγ N hN
  obtain ⟨M, hM, hint, hnon, hell⟩ := h γ hγ
  have hs := hM.trans hN.symm
  obtain ⟨hi, hv⟩ := stableOrbitalValues_eq_of_density_eq D C M N hs f
  refine ⟨hi.mp hint, fun e => hv.symm.trans (hnon e), fun e => ?_⟩
  rw [← hv, hell e, CompactFormMeasure.volume_eq D C M.densityScale_pos hs
    (M.compactForm e) (N.compactForm e)]

/-- For every ambient Haar measure, one unit-density package of centralizer
measures satisfying Kottwitz's formula at each semisimple point gives the full
stable orbital formula. -/
def HarrisKottwitzOnePackageReductionStatement : Prop :=
  have := ‹FiniteDimensional L W›;
  ∀ (ν : Measure G₁), IsHaarMeasure ν → ∀ f : G → ℂ,
    (∀ δ : G, IsSemisimple D C δ → ∃ M : StableClassMeasures D C ν δ,
      M.densityScale = 1 ∧
      (∀ i, Integrable
        (twistedOrbitFunction (MonoidHom.id G₁) (normalized σ (M.representatives i))
          (orbitalTest D (M.representatives i) f)) (M.orbital i).quotient) ∧
      (¬ IsElliptic D C δ → stableOrbitalIntegral D C M f = 0) ∧
      ∀ e : IsElliptic D C δ, stableOrbitalIntegral D C M f =
        compactFormSign D C δ * LinearMap.trace ℂ (ℂ ⊗[L] W)
            (D.coefficientRepresentation ρ δ) /
          (((M.compactForm e).measure Set.univ).toReal : ℂ)) →
    HasStableOrbitalValues D C ρ ν f

theorem harrisKottwitzOnePackageReduction :
    HarrisKottwitzOnePackageReductionStatement D C ρ := by
  intro ν hν f h
  letI : IsHaarMeasure ν := hν
  exact hasStableOrbitalValues_of_one_unitDensity_package D C ρ h

end Langlands.Shimura.KottwitzReal
