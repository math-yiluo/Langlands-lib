import Langlands.Global.HermitianAdelicPairing
import Langlands.Global.QuadraticPhaseSeries
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.AdelesLocallyCompactProof

/-! # Fourier invariance for the Hermitian phase series -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Shimura Langlands.Algebra Langlands.Automorphic.CuspidalWhittaker
open scoped TensorProduct ENNReal NNReal

namespace Langlands.Global.WeilSiegel

/-- An additive automorphism permuting a subgroup with a domain of mass one
preserves Haar measure. -/
theorem measurePreserving_of_latticePermutation {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] (μ : Measure G)
    [μ.IsAddHaarMeasure] {Γ : AddSubgroup G} [Countable Γ] {s : Set G}
    (hs : IsAddFundamentalDomain Γ s μ) (hvol : μ s = 1) (T : G ≃ₜ+ G)
    (E : Γ ≃ Γ) (hE : ∀ γ : Γ, T γ = E γ) : MeasurePreserving T μ μ := by
  have : (μ.map T).IsAddHaarMeasure := T.isAddHaarMeasure_map μ
  obtain ⟨c, hm⟩ : ∃ c : ℝ≥0, μ.map T = c • μ := ⟨_, isAddLeftInvariant_eq_smul _ _⟩
  have hq : MeasureTheory.QuasiMeasurePreserving T μ μ := by
    refine ⟨T.continuous.measurable, ?_⟩
    rw [hm]
    exact .smul_left .rfl _
  have hp : IsAddFundamentalDomain Γ (T ⁻¹' s) μ := by
    refine hs.preimage_of_equiv hq E.symm.bijective ?_
    intro γ x
    change T ((E.symm γ : G) + x) = (γ : G) + T x
    rw [map_add, hE, E.apply_symm_apply]
  have h1 : μ.map T s = 1 := by
    exact (T.toHomeomorph.isClosedEmbedding.measurableEmbedding.map_apply μ s).trans
      ((hp.measure_eq hs).trans hvol)
  rw [hm, Measure.smul_apply, hvol, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
  refine ⟨T.continuous.measurable, ?_⟩
  have hc : c = 1 := by exact_mod_cast h1
  rw [hm, hc, one_smul]

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Xf" => (Bf × Bf × Bf)
local notation "Z" => (X × Xf)

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology

/-- Continuous change of variable for a rational unit. -/
def continuousFrameRight (t : Bˣ) : Z ≃ₜ+ Z where
  toAddEquiv := adelicFrameRight t
  continuous_toFun := by
    change Continuous fun x : Z => (frameRight (1 ⊗ₜ[ℚ] t.val) x.1, frameRight (1 ⊗ₜ[ℚ] t.val) x.2)
    unfold frameRight
    fun_prop
  continuous_invFun := by
    change Continuous fun x : Z => (frameRight (1 ⊗ₜ[ℚ] (t⁻¹).val) x.1, frameRight (1 ⊗ₜ[ℚ] (t⁻¹).val) x.2)
    unfold frameRight
    fun_prop

section
variable {R D Y : Type} [CommRing R] [Ring D] [Algebra R D] [TopologicalSpace R]
    [IsTopologicalRing R] [TopologicalSpace D] [IsTopologicalRing D] [IsModuleTopology R D]
    [TopologicalSpace Y] (τ : AlgebraInvolution R D) (d : D)
    {u v : Y → D × D × D}

omit [IsTopologicalRing R] in
private theorem continuous_pair (hu : Continuous u) (hv : Continuous v) :
    Continuous fun y => framePair τ d (u y) (v y) := by
  have ht : Continuous τ := IsModuleTopology.continuous_of_linearMap τ.linear
  exact (((ht.comp hu.fst).mul continuous_const).mul hv.fst).add
    (((ht.comp hu.snd.fst).mul hv.snd.snd).add ((ht.comp hu.snd.snd).mul hv.snd.fst))

private theorem continuous_polar (hu : Continuous u) (hv : Continuous v) :
    Continuous fun y => frameTracePolar τ d (u y) (v y) :=
  (IsModuleTopology.continuous_of_linearMap (regularTrace R D)).comp
    ((continuous_pair τ d hu hv).add (continuous_pair τ d hv hu))

private theorem continuous_value (t : D) (hu : Continuous u) :
    Continuous fun y => frameTraceValue τ d t (u y) :=
  (IsModuleTopology.continuous_of_linearMap (regularTrace R D)).comp
    (continuous_const.mul (continuous_pair τ d hu hu))

end

theorem continuous_splitCharacter {Y : Type} [TopologicalSpace Y] {u : Y → ℝ} {v : Y → Af}
    (hu : Continuous u) (hv : Continuous v) : Continuous fun y => splitCharacter (u y) (v y) :=
  (continuous_unitExp.comp hu).mul
    ((continuous_adelicCharacter ℚ).comp (continuous_const.prodMk hv))

variable (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)

theorem continuous_adelicFramePairing :
    Continuous fun x : Z × Z => adelicFramePairing σ a x.1 x.2 :=
  continuous_splitCharacter
    (continuous_polar _ _ continuous_fst.fst continuous_snd.fst)
    (continuous_polar _ _ continuous_fst.snd continuous_snd.snd)

theorem continuous_adelicFramePhase (t : symmetricFrequency σ) :
    Continuous (adelicFramePhase σ a t) :=
  continuous_splitCharacter
    (continuous_value _ _ _ continuous_fst) (continuous_value _ _ _ continuous_snd)

theorem measurePreserving_continuousFrameRight (μ : Measure Z) [μ.IsAddHaarMeasure] {s : Set Z}
    (hs : IsAddFundamentalDomain (frameLattice B) s μ) (hvol : μ s = 1) (t : Bˣ) :
    MeasurePreserving (continuousFrameRight t) μ μ := by
  obtain ⟨E, hE⟩ := adelicFrameRight_permutes t
  exact measurePreserving_of_latticePermutation μ hs hvol (continuousFrameRight t) E hE

/-- Poisson summation on the rational triples for translates of modulations
implies Fourier invariance of the sum over symmetric unit frequencies,
including the evaluation and integral terms. -/
theorem quadraticPhaseSeries_adelicFrame_fourier [IsSimpleRing B] (ha : IsUnit (a : B))
    (μ : Measure Z) [μ.IsAddHaarMeasure] {s : Set Z}
    (hs : IsAddFundamentalDomain (frameLattice B) s μ) (hvol : μ s = 1)
    (f : Z → ℂ) (hf : Integrable f μ)
    (hF : Integrable (phaseFourier μ (adelicFramePairing σ a) f) μ)
    (hsum : Summable fun γ : frameLattice B => ‖f γ‖)
    (hp : HasPhasePoisson μ (adelicFramePairing σ a) (frameLattice B) f) :
    quadraticPhaseSeries μ (adelicFramePhase σ a) (phaseFourier μ (adelicFramePairing σ a) f) =
      quadraticPhaseSeries μ (adelicFramePhase σ a) f := by
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have : μ.IsNegInvariant := IsAddHaarMeasure.isNegInvariant_of_regular μ
  refine quadraticPhaseSeries_fourier μ (adelicFramePairing σ a) (frameLattice B)
    (adelicFramePairing_add_right σ a) (adelicFramePairing_add_left σ a) hs f hf hF hp hvol
    (adelicFramePairing_lattice σ a) (adelicFramePairing_separating σ a ha) ?_ hsum
    (adelicFramePhase σ a) (frequencyInversion σ) ?_ (adelicFramePhase_lattice σ a) ?_
  · intro γ
    exact (continuous_subtype_val.comp ((continuous_adelicFramePairing σ a).comp
      (continuous_const.prodMk continuous_id))).measurable
  · intro t
    exact (continuous_subtype_val.comp (continuous_adelicFramePhase σ a t)).measurable
  · intro t
    refine ⟨(continuousFrameRight t.val).toHomeomorph.toMeasurableEquiv,
      measurePreserving_continuousFrameRight μ hs hvol t.val, map_add (adelicFrameRight t.val),
      adelicFrameRight_permutes t.val, adelicFramePhase_add σ a t, adelicFramePhase_inversion σ a t⟩

end Langlands.Global.WeilSiegel
