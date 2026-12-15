import Langlands.Global.HermitianWignerUniform
import Langlands.Global.HermitianMassComparison

/-! # From phase space reduction to Hermitian test orbits -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Langlands.Shimura Set Filter
open scoped TensorProduct Classical

namespace Langlands.Global.WeilSiegel

open RankinSelbergGlobal.SchwartzBruhatProof Langlands.Automorphic.CuspidalWhittaker
variable {d : ℕ} {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
    (b : Basis (Fin d) ℚ (B × B × B))
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "X" => (A × A × A)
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
variable (σ : AlgebraInvolution ℚ B) (a : rationalLevels σ)
local notation "W" => FrameWignerSpace b σ a
local notation "G" => Equiv.Perm W
variable [IsSimpleRing B] {r : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))
local notation "H" => FramePhasePerm (B := B)

/-- The diagonal rational shear for a rational modulation parameter. -/
def frameRationalShear (u : Dual ℚ B) : H :=
  framePhaseShear (frameModulationShift σ c (u.baseChange ℝ) (u.baseChange Af))

/-- Reduction in phase space by rational shears and the Fourier rotation. -/
def HasFramePhaseReduction : Prop :=
  ∃ S : Set H, HasFramePhaseBounds S ∧ ∀ t : ℝ, ∀ ht : 0 < t, ∀ u : Dual ℝ A,
    ∃ γ ∈ Subgroup.closure (frameGenerators framePhaseRotation (frameRationalShear σ c)),
      ∃ s : ℝ, ∃ hs : 1 ≤ s, ∃ k ∈ S,
        framePhaseShear (frameModulationShift σ c u 0) * framePhaseScale t ht =
          γ * (framePhaseScale s (zero_lt_one.trans_le hs) * k)

variable (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind)
local notation "w₀" => frameWignerFourier b σ a ha
def frameRationalModulation (u : Dual ℚ B) : G :=
  frameWignerModulation b σ a ((2 * Real.pi) • u.baseChange ℝ) (u.baseChange Af)
local notation "n₀" => frameRationalModulation b σ a

set_option maxHeartbeats 1200000 in
/-- Each word in the phase generators lifts to a word in the test generators. -/
theorem exists_frameWignerLift {γ : H}
    (hγ : γ ∈ Subgroup.closure (frameGenerators framePhaseRotation (frameRationalShear σ c))) :
    ∃ g ∈ Subgroup.closure (frameGenerators w₀ n₀), FrameWignerCovariant b σ a g γ := by
  induction hγ using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | ⟨u,rfl⟩
    · exact ⟨w₀, Subgroup.subset_closure (mem_insert _ _), frameWignerCovariant_fourier b σ a ha⟩
    · exact ⟨n₀ u, Subgroup.subset_closure (mem_insert_of_mem _ (mem_range_self u)),
        frameWignerCovariant_modulation b σ a (u.baseChange ℝ) (u.baseChange Af) c⟩
  | one => exact ⟨1,one_mem _,fun _ _ => rfl⟩
  | mul _ _ _ _ hx hy =>
    obtain ⟨g,hg,h⟩ := hx
    obtain ⟨g',hg',h'⟩ := hy
    exact ⟨g * g',mul_mem hg hg',h.mul h'⟩
  | inv _ _ hx =>
    obtain ⟨g,hg,h⟩ := hx
    exact ⟨g⁻¹,inv_mem hg,h.inv⟩

include ha hσ in
set_option maxHeartbeats 1600000 in
/-- Phase reduction gives all transformation and majorization conditions
for the Hermitian mass comparison. -/
theorem HasFramePhaseReduction.reducedTests (h : HasFramePhaseReduction σ c)
    (L : Submodule ℤ B) [Submodule.IsLattice ℚ L] : HasReducedFrameTests σ a b L := by
  obtain ⟨S,hS,hred⟩ := h
  let C := frameWignerBlock b σ a S
  let := blockTopology C
  let := blockTopology_locallyCompact C
  let τ : ℝ → G := fun s => if hs : 0 < s then frameWignerDilation b σ a hσ s hs else 1
  let D : ℝˣ → Dual ℝ A → G := fun t u => frameWignerModulation b σ a u 0 * τ t
  let f : SchwartzMap X ℂ → W := fun φ => ⟨frameBoxTest L φ,isFrameWignerTest_box b σ a ha L φ⟩
  refine ⟨G, inferInstance, blockTopology C, blockTopology_locallyCompact C, w₀, n₀, C, τ, D,
    fun φ g => (g (f φ)).val, blockTopology_compact C, ?_, ?_⟩
  · intro t ht u
    let v := (2 * Real.pi)⁻¹ • u
    obtain ⟨γ,hγ,s,hs,k,hk,he⟩ := hred t ht v
    obtain ⟨g,hg,hcov⟩ := exists_frameWignerLift b σ a c ha hγ
    refine ⟨g,hg,s,hs,(τ s)⁻¹ * (g⁻¹ * D t u), ⟨k,hk,?_⟩,by simp⟩
    have hd : FrameWignerCovariant b σ a (D t u)
        (framePhaseShear (frameModulationShift σ c v 0) * framePhaseScale t ht) := by
      have hm := frameWignerCovariant_modulation b σ a v 0 c
      rw [show (2 * Real.pi) • v = u from smul_inv_smul₀ (by positivity) _] at hm
      unfold D τ
      rw [dite_eq_left ht]
      exact hm.mul (frameWignerCovariant_dilation b σ a hσ t ht)
    rw [he] at hd
    have hs' := zero_lt_one.trans_le hs
    unfold τ
    rw [dite_eq_left hs']
    simpa using (frameWignerCovariant_dilation b σ a hσ s hs').inv.mul (hcov.inv.mul hd)
  · refine ⟨fun φ => hS.local_bound b σ a ha (f φ), fun φ g => (g (f φ)).property.1,
      ?_, ?_, ?_, ?_⟩
    · intro φ t ht u
      unfold D τ
      rw [dite_eq_left ht]
      rfl
    · intro φ s hs k _
      refine ⟨1,norm_one,?_⟩
      unfold τ
      rw [dite_eq_left (zero_lt_one.trans_le hs),one_smul]
      rfl
    · intro φ g
      exact ⟨1,norm_one,(one_smul ℂ _).symm⟩
    · intro φ u g
      exact ⟨1,norm_one,(one_smul ℂ _).symm⟩

end Langlands.Global.WeilSiegel
