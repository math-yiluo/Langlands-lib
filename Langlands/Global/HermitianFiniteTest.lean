import Langlands.Global.HermitianRationalLevel
import Langlands.Global.FiniteAdelicLatticeHaar
import Mathlib.MeasureTheory.Measure.Support

/-! # A compact open test for the two Hermitian stabilizers -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Shimura
open scoped TensorProduct ENNReal

namespace Langlands.Global.WeilSiegel

open RationalLattice

local notation "Af" => FiniteAdeles ℚ

variable {B : Type*} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "Bf" => Af ⊗[ℚ] B
local notation "Xf" => (Bf × Bf × Bf)
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : MeasurableSpace (Af ⊗[ℚ] B) := borel _

/-- The diagonal line with coefficient `a` and a hyperbolic plane at all finite places. -/
def finiteFrameValue (a : rationalLevels σ) (x : Xf) : Bf :=
  let τ := σ.baseChange Af
  τ x.1 * finiteLevel σ a * x.1 + (τ x.2.1 * x.2.2 + τ x.2.2 * x.2.1)

theorem finiteFrameValue_first (a : rationalLevels σ) :
    finiteFrameValue σ a (1, 0, 0) = finiteLevel σ a := by
  simp [finiteFrameValue]

theorem finiteFrameValue_second (a : rationalLevels σ) :
    finiteFrameValue σ a (0, 1, 0) = finiteLevel σ 0 := by
  simp [finiteFrameValue, finiteLevel]

/-- A common test for the diagonal vector and the first hyperbolic vector. -/
def frameBox (L : Submodule ℤ B) : Set Xf :=
  let U := (completedIntegralLattice L : Set Bf)
  U ×ˢ U ×ˢ U

theorem frameBox_mem (L : Submodule ℤ B) (h1 : (1 : B) ∈ L) :
    (1, 0, 0) ∈ frameBox L ∧ (0, 1, 0) ∈ frameBox L := by
  have hz := (completedIntegralLattice L).zero_mem
  have hu : (1 : Bf) ∈ completedIntegralLattice L := by
    apply subset_closure
    exact ⟨1, h1, rfl⟩
  exact ⟨⟨hu, hz, hz⟩, ⟨hz, hu, hz⟩⟩

variable [Module.Finite ℚ B]

theorem continuous_finiteFrameValue (a : rationalLevels σ) : Continuous (finiteFrameValue σ a) := by
  let : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
  have hτ : Continuous (σ.baseChange Af) :=
    IsModuleTopology.continuous_of_linearMap (σ.baseChange Af).linear
  exact (((hτ.comp continuous_fst).mul continuous_const).mul continuous_fst).add
    (((hτ.comp continuous_snd.fst).mul continuous_snd.snd).add
      ((hτ.comp continuous_snd.snd).mul continuous_snd.fst))

theorem frameBox_compact_open (L : Submodule ℤ B) [Submodule.IsLattice ℚ L] :
    IsCompact (frameBox L) ∧ IsOpen (frameBox L) := by
  obtain ⟨hc, ho⟩ := isCompact_isOpen_completedIntegralLattice L
  exact ⟨hc.prod (hc.prod hc), ho.prod (ho.prod ho)⟩

variable (L : Submodule ℤ B) (ν : rationalLevels σ → Measure
  ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B))) (m : rationalLevels σ → ℝ) (c : ℝ)

/-- Mass discrepancy weighted by the finite orbital integral of the box indicator. -/
def frameWeight (i : rationalLevels σ) : ℂ :=
  ((m i - c) * (ν i).real (frameBox L) : ℝ)

omit [Module.Finite ℚ B] in
theorem finiteLevel_mem_of_frameWeight_ne_zero (a : rationalLevels σ)
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i)
    (i : rationalLevels σ) (hi : frameWeight σ L ν m c i ≠ 0) :
    finiteLevel σ i ∈ finiteFrameValue σ a '' frameBox L := by
  have h : ν i (frameBox L) ≠ 0 := by
    intro h
    apply hi
    simp [frameWeight, Measure.real, h]
  exact exists_mem_of_measure_ne_zero_of_ae h (ae_restrict_of_ae (hν i))

omit [Module.Finite ℚ B] in
theorem mass_eq_of_frameWeight_eq_zero (ho : IsOpen (frameBox L))
    {i : rationalLevels σ} {x : Xf} (hx : x ∈ frameBox L) (hs : x ∈ (ν i).support)
    (hfin : ν i (frameBox L) ≠ ∞) (h : frameWeight σ L ν m c i = 0) : m i = c := by
  have hp := (Measure.mem_support_iff_forall x).mp hs _ (ho.mem_nhds hx)
  have he := Complex.ofReal_eq_zero.mp h
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right ((measureReal_ne_zero_iff hfin).mpr hp.ne'))

/-- The box discrepancy satisfies the compact support condition of the
rational chart comparison. -/
theorem frameWeight_compact [Submodule.IsLattice ℚ L] (a : rationalLevels σ)
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i) :
    ∃ K : Set Bf, IsCompact K ∧ ∀ i, frameWeight σ L ν m c i ≠ 0 → finiteLevel σ i ∈ K :=
  ⟨_, (frameBox_compact_open L).1.image (continuous_finiteFrameValue σ a),
    finiteLevel_mem_of_frameWeight_ne_zero σ L ν m c a hν⟩

/-- The two stabilizer masses both equal the ambient mass if the box
discrepancy vanishes and the two indicated orbital integrals are finite
and have the indicated representatives in their supports. -/
theorem masses_eq_of_frameWeight_eq_zero [Submodule.IsLattice ℚ L] (h1 : (1 : B) ∈ L)
    (a : rationalLevels σ) (ha : (1, 0, 0) ∈ (ν a).support) (hz : (0, 1, 0) ∈ (ν 0).support)
    (hfa : ν a (frameBox L) ≠ ∞) (hfz : ν 0 (frameBox L) ≠ ∞)
    (h : ∀ i, frameWeight σ L ν m c i = 0) : m a = c ∧ m 0 = c := by
  obtain ⟨ha', hz'⟩ := frameBox_mem L h1
  have ho := (frameBox_compact_open L).2
  exact ⟨mass_eq_of_frameWeight_eq_zero σ L ν m c ho ha' ha hfa (h a),
    mass_eq_of_frameWeight_eq_zero σ L ν m c ho hz' hz hfz (h 0)⟩

end Langlands.Global.WeilSiegel
