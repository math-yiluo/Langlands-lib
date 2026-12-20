import Langlands.Global.HermitianExtendedLevi
import Langlands.Global.HermitianFrameComparison

/-! # Real chart comparison for a diagonal block of arbitrary positive rank -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura NumberField
open scoped TensorProduct

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal RankinSelbergGlobal.EqualAnalytic
variable {ι D : Type} [Fintype ι] [Ring D] [Algebra ℚ D] [Module.Finite ℚ D]
local notation "A" => ℝ ⊗[ℚ] D
local notation "Af" => FiniteAdeles ℚ
local notation "F" => Af ⊗[ℚ] D
local notation "Z" => adelicPlaneSpace ι D
open Set
open scoped Classical ENNReal Pointwise
local notation "X" => planeSpaceOver ι D ℝ
local notation "Xf" => planeSpaceOver ι D Af
private local instance : T2Space Af := Langlands.Shimura.t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace F := moduleTopology Af F
private local instance : IsModuleTopology Af F := ⟨rfl⟩
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace F := borel F
private local instance : BorelSpace F := ⟨rfl⟩
private local instance : T2Space F := (planeCoefficientCoordinates (D := D) Af).symm.t2Space
private local instance : SecondCountableTopology F :=
  (planeCoefficientCoordinates (D := D) Af).secondCountableTopology
private local instance : IsTopologicalRing F := IsModuleTopology.isTopologicalRing Af F
private local instance : LocallyCompactSpace F :=
  (planeCoefficientCoordinates (D := D) Af).isClosedEmbedding.locallyCompactSpace
open Langlands.Automorphic.CuspidalWhittaker
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
local notation "E" => (ι → A)
variable (θ : AlgebraInvolution ℚ D) (c : ι → D)
local notation "σ" => θ.baseChange ℝ

/-- The diagonal summand in the value of the extended form at infinity. -/
def realPlaneBlock (x : E) : A := diagonalPair (σ) (fun i => (1:ℝ) ⊗ₜ[ℚ] c i) x x

omit [Module.Finite ℚ D] in
theorem realPlaneBlock_symmetric (hc : ∀ i, θ (c i) = c i) (x : E) :
    (σ) (realPlaneBlock θ c x) = realPlaneBlock θ c x := by
  apply diagonalPair_swap
  intro i
  rw [AlgebraInvolution.baseChange_tmul,hc]

omit [Module.Finite ℚ D] in
theorem realPlaneBlock_smul (r : ℝ) (x : E) :
    realPlaneBlock θ c (r • x) = r ^ 2 • realPlaneBlock θ c x := by
  simp only [realPlaneBlock,diagonalPair,Pi.smul_apply,AlgebraInvolution.apply_smul,
    smul_mul_assoc,mul_smul_comm,smul_smul,sq,Finset.smul_sum]

/-- Half the dimension of the diagonal block for a second-kind involution. -/
def planeBlockIndex (ι : Type) [Fintype ι] : ℕ := Fintype.card ι * finrank ℝ θ.realSkew

variable [IsSimpleRing D]

theorem finrank_realPlaneBlock (hθ : θ.IsSecondKind) :
    finrank ℝ E = 2 * planeBlockIndex θ ι := by
  rw [Module.finrank_pi_fintype]
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul,finrank_real_eq_twice_skew θ hθ,
    planeBlockIndex]
  ring

theorem finrank_realPlaneSpace (hθ : θ.IsSecondKind) :
    finrank ℝ X = 2 * (planeBlockIndex θ ι + 2 * finrank ℝ θ.realSkew) := by
  rw [Module.finrank_prod,Module.finrank_prod,finrank_realPlaneBlock θ hθ,
    finrank_real_eq_twice_skew θ hθ]
  omega

theorem planeBlockIndex_pos [Nonempty ι] (hθ : θ.IsSecondKind) : 0 < planeBlockIndex θ ι := by
  apply Nat.mul_pos Fintype.card_pos
  have h : 0 < finrank ℝ A := by rw [finrank_baseChange]; exact finrank_pos
  rw [finrank_real_eq_twice_skew θ hθ] at h
  omega

variable (K : Set (planeSpaceOver ι D (FiniteAdeles ℚ)))
    (ν : rationalLevels θ → Measure (planeSpaceOver ι D (FiniteAdeles ℚ)))
    (m : rationalLevels θ → ℝ) (a : ℝ)

/-- Weight of the discrepancy on the finite test set at a single rational level. -/
def planeFiniteWeight (i : rationalLevels θ) : ℂ := ((m i - a) * (ν i).real K : ℝ)

omit [IsSimpleRing D] in
theorem planeFiniteWeight_compact (hK : IsCompact K)
    (hν : ∀ i, ∀ᵐ x ∂ν i, planeValueOver θ c Af x = finiteLevel θ i) :
    ∃ S : Set F, IsCompact S ∧ ∀ i, planeFiniteWeight θ K ν m a i ≠ 0 → finiteLevel θ i ∈ S := by
  refine ⟨planeValueOver θ c Af '' K,hK.image (continuous_planeValueOver θ c Af),fun i hi => ?_⟩
  have h : ν i K ≠ 0 := by
    intro h
    apply hi
    simp [planeFiniteWeight,Measure.real,h]
  exact exists_mem_of_measure_ne_zero_of_ae h (ae_restrict_of_ae (hν i))

omit [IsSimpleRing D] [Fintype ι] [Module.Finite ℚ D] in
theorem mass_eq_of_planeFiniteWeight_zero (ho : IsOpen K)
    (i : rationalLevels θ) (hs : ∃ x ∈ K, x ∈ (ν i).support)
    (hfin : ν i K ≠ ∞) (hw : planeFiniteWeight θ K ν m a i = 0) : m i = a := by
  obtain ⟨x,hx,h⟩ := hs
  have hp := (Measure.mem_support_iff_forall x).mp h K (ho.mem_nhds hx)
  have he := Complex.ofReal_eq_zero.mp hw
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right ((measureReal_ne_zero_iff hfin).mpr hp.ne'))

variable (dx : Measure (ι → ℝ ⊗[ℚ] D)) (dw : Measure θ.realSkew) (dy : Measure (ℝ ⊗[ℚ] D)ˣ)
    (f : (ι → ℝ ⊗[ℚ] D) → (ℝ ⊗[ℚ] D)ˣ → (ℝ ⊗[ℚ] D) → ℂ) (κ : (ℝ ⊗[ℚ] D) → ℂ)

/-- Modulated chart integrals for the extended space with a common finite test set. -/
def planeChartSum (t : ℝˣ) (u : Dual ℝ A) : ℂ :=
  chartLevelSum (planeFiniteWeight θ K ν m a) (σ) (realPlaneBlock θ c) θ.realSkew.subtype
    dx dw dy (realLevel θ) f κ (planeBlockIndex θ ι + 2 * finrank ℝ θ.realSkew) t u

/-- A bound uniform in both the dilation and the modulation detects every level
whose finite measure charges the test set. -/
theorem mass_eq_of_planeChartSum [Nonempty ι] [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure]
    [dy.IsMulLeftInvariant] (hθ : θ.IsSecondKind) (hc : ∀ i, θ (c i) = c i)
    (hK : IsCompact K) (ho : IsOpen K)
    (hν : ∀ i, ∀ᵐ x ∂ν i, planeValueOver θ c Af x = finiteLevel θ i)
    (hf : (∫ x, ∫ w, ∫ y, f x y w ∂dy ∂dw ∂dx) = 1)
    (hκ : HasCompactSupport κ) (hcont : ContinuousAt κ 0) (h0 : κ 0 ≠ 0)
    {M : ℝ} (hM : ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u,
      ‖planeChartSum θ c K ν m a dx dw dy f κ t u‖ ≤ M)
    (i : rationalLevels θ) (hs : ∃ x ∈ K, x ∈ (ν i).support) (hfin : ν i K ≠ ∞) : m i = a := by
  obtain ⟨S,hS,hw⟩ := planeFiniteWeight_compact θ c K ν m a hK hν
  apply mass_eq_of_planeFiniteWeight_zero θ K ν m a ho i hs hfin
  exact rationalWeight_eq_zero_of_chartLevelSum θ (planeFiniteWeight θ K ν m a)
    (realPlaneBlock θ c) θ.realSkew.subtype dx dw dy f κ (finrank_realPlaneBlock θ hθ)
    (planeBlockIndex_pos θ hθ) rfl (realPlaneBlock_symmetric θ c hc) (fun w => w.property)
    (realPlaneBlock_smul θ c) hf hS hw hκ hcont h0 hM i

end Langlands.Global.WeilSiegel
