import Langlands.Global.FourierPositiveBump
import Langlands.Global.HermitianPhaseDecay

/-! # Cutting off the middle variable in a product frame test -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField Filter Topology Set
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

variable {d : ℕ}
variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
    (a : rationalLevels σ)
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Z" => ((A × A × A) × (Bf × Bf × Bf))
local notation "μ₀" => frameHaar b
local notation "Q" => adelicFramePhase σ a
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
private local instance : T2Space Af := Shimura.t2Space_finiteAdeles ℚ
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

local notation "Xf" => (Bf × Bf × Bf)
local notation "X" => (A × A × A)

/-- A separated frame test with a common real bump in the three coordinates. -/
def frameProductTest (p : A → ℝ) (φ : Xf → ℂ) (z : Z) : ℂ :=
  ((p z.1.1 * (p z.1.2.1 * p z.1.2.2) : ℝ) : ℂ) * φ z.2

private def planeCharacter (t : symmetricFrequency σ) (y z : A) : Circle :=
  (Q t ((0, y, z), 0))⁻¹

omit [Module.Finite ℚ B] in
private theorem planeCharacter_add (t : symmetricFrequency σ) (y x z : A) :
    planeCharacter σ a t y (x + z) = planeCharacter σ a t y x * planeCharacter σ a t y z := by
  simp only [planeCharacter, adelicFramePhase, frameTraceValue, framePair, map_zero,
    zero_mul, mul_zero, zero_add, Prod.fst_zero, Prod.snd_zero, map_add, add_mul, mul_add]
  rw [add_add_add_comm, ← mul_inv, ← splitCharacter_add, add_zero]

omit [Module.Finite ℚ B] in
private theorem phase_split (t : symmetricFrequency σ) (x y z : A) (v : Xf) :
    (Q t ((x, y, z), v))⁻¹ = (Q t ((x, 0, 0), 0))⁻¹ * planeCharacter σ a t y z * (Q t (0, v))⁻¹ := by
  simp only [planeCharacter, adelicFramePhase, frameTraceValue, framePair, Prod.fst_zero,
    Prod.snd_zero, map_zero, zero_mul, mul_zero, zero_add, add_zero]
  rw [← mul_inv, ← mul_inv, ← splitCharacter_add, ← splitCharacter_add]
  simp only [add_zero, zero_add, mul_add, map_add]

set_option maxHeartbeats 800000 in
theorem norm_framePhaseIntegral_cutoff (dx : Measure A) [dx.IsAddHaarMeasure]
    (p : A → ℝ) (hc : Continuous p) (hs : HasCompactSupport p) (hn : ∀ x, 0 ≤ p x)
    (hp : HasNonnegativeFourier dx p) (φ : Xf → ℂ) (u : A → ℝ)
    (hu : Continuous u) (hb : ∀ y, u y ∈ Icc (0 : ℝ) 1) (t : symmetricFrequency σ) :
    ‖framePhaseIntegral b σ a (fun z => (u z.1.2.1 : ℂ) * frameProductTest p φ z) t‖ ≤
      ‖framePhaseIntegral b σ a (frameProductTest p φ) t‖ := by
  let ν : Measure Xf := addHaar
  let : ν.IsAddHaarMeasure := inferInstanceAs (addHaar (G := Xf)).IsAddHaarMeasure
  let ρ := (dx.prod (dx.prod dx)).prod ν
  let : (dx.prod dx).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : (dx.prod (dx.prod dx)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let : ρ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let F : A → ℂ := fun x => (p x : ℂ) * (((Q t ((x, 0, 0), 0))⁻¹ : Circle) : ℂ)
  let H : Xf → ℂ := fun v => φ v * (((Q t (0, v))⁻¹ : Circle) : ℂ)
  let G := fun (q : A → ℝ) (w : A × A) =>
    ((q w.1 * p w.2 : ℝ) : ℂ) * (planeCharacter σ a t w.1 w.2 : ℂ)
  have he (q : A → ℝ) (f : Z → ℂ) (hf : ∀ z, f z =
      ((p z.1.1 * (q z.1.2.1 * p z.1.2.2) : ℝ) : ℂ) * φ z.2) :
      (∫ z, f z * (((Q t z)⁻¹ : Circle) : ℂ) ∂ρ) =
        ((∫ x, F x ∂dx) * ∫ w, G q w ∂dx.prod dx) * ∫ v, H v ∂ν := by
    rw [← integral_prod_mul, ← integral_prod_mul]
    apply integral_congr_ae
    refine ae_of_all _ ?_
    rintro ⟨⟨x, y, z⟩, v⟩
    dsimp only
    rw [phase_split]
    simp only [hf, G, F, H, Circle.coe_mul, Complex.ofReal_mul]
    ring
  have hχ : Continuous (fun w : A × A => planeCharacter σ a t w.1 w.2) :=
    ((continuous_adelicFramePhase σ a t).comp
      ((continuous_const.prodMk continuous_id').prodMk continuous_const)).inv
  have hle : ‖∫ w, G (fun y => u y * p y) w ∂dx.prod dx‖ ≤ ‖∫ w, G p w ∂dx.prod dx‖ :=
    hp.norm_integral_cutoff dx hc hs p hc hs hn u hu hb _ hχ (planeCharacter_add σ a t)
  unfold framePhaseIntegral
  rw [isAddLeftInvariant_eq_smul μ₀ ρ, integral_smul_nnreal_measure, integral_smul_nnreal_measure,
    NNReal.smul_def, NNReal.smul_def, norm_smul, norm_smul, he (fun y => u y * p y) _ (fun z => by
      simp only [frameProductTest, Complex.ofReal_mul]; ring), he p (frameProductTest p φ) (fun _ => rfl),
    norm_mul, norm_mul, norm_mul, norm_mul]
  gcongr

end Langlands.Global.WeilSiegel
