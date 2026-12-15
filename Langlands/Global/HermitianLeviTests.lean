import Langlands.Global.HermitianWignerLevi

/-! # Reduction of Hermitian tests over division algebras -/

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
variable [IsSimpleRing B] {r : ℕ} (c : Basis (Fin r) ℚ (rationalLevels σ))

/-- The rational transformations on tests, including right changes of frame. -/
def frameLeviGenerators {G : Type} (w : G) (n : Dual ℚ B → G) (l : Bˣ → G) : Set G :=
  frameGenerators w n ∪ range l

/-- Orbit conditions with the rational diagonal allowed in the reduction cover. -/
def HasLeviFrameTests (L : Submodule ℤ B) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : LocallyCompactSpace G)
    (w : G) (n : Dual ℚ B → G) (l : Bˣ → G) (C : Set G) (τ : ℝ → G) (D : ℝˣ → Dual ℝ A → G)
    (F : SchwartzMap X ℂ → G → Z → ℂ), IsCompact C ∧
    (∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u, ∃ γ ∈ Subgroup.closure (frameLeviGenerators w n l),
      ∃ s : ℝ, 1 ≤ s ∧ ∃ k ∈ C, D t u = γ * (τ s * k)) ∧
    IsFrameTestOrbit b σ a L w n C τ D F ∧
    ∀ φ t g, F φ (l t * g) = F φ g ∘ adelicFrameRight t⁻¹

local notation "G" => Equiv.Perm W
variable (ha : IsUnit (a : B)) (hσ : σ.IsSecondKind)
local notation "w₀" => frameWignerFourier b σ a ha
local notation "n₀" => frameRationalModulation b σ a
local notation "l₀" => frameWignerLevi b σ a ha

include ha hσ c in
set_option maxHeartbeats 1800000 in
/-- Phase reduction and Wigner covariance give a compact family of tests after
rational transformations and a large positive dilation. -/
theorem hasLeviFrameTests (hdiv : ∀ t : B, t ≠ 0 → IsUnit t)
    (L : Submodule ℤ B) [Submodule.IsLattice ℚ L] : HasLeviFrameTests b σ a L := by
  obtain ⟨S,hS,hred⟩ := hasFrameLeviReduction σ c hdiv
  let C := frameWignerBlock b σ a S
  let := blockTopology C
  let := blockTopology_locallyCompact C
  let τ : ℝ → G := fun s => if hs : 0 < s then frameWignerDilation b σ a hσ s hs else 1
  let D : ℝˣ → Dual ℝ A → G := fun t u => frameWignerModulation b σ a u 0 * τ t
  let f : SchwartzMap X ℂ → W := fun φ => ⟨frameBoxTest L φ,isFrameWignerTest_box b σ a ha L φ⟩
  refine ⟨G, inferInstance, blockTopology C, blockTopology_locallyCompact C, w₀, n₀, l₀, C, τ, D,
    fun φ g => (g (f φ)).val, blockTopology_compact C, ?_, ?_, fun _ _ _ => rfl⟩
  · intro t ht u
    let v := (2 * Real.pi)⁻¹ • u
    obtain ⟨γ,hγ,d, s,hs,k,hk,he⟩ := hred t ht v
    obtain ⟨g,hg,hcov⟩ := exists_frameWignerLift b σ a c ha hγ
    have hg' : l₀ d * g ∈ Subgroup.closure (frameLeviGenerators w₀ n₀ l₀) :=
      mul_mem (Subgroup.subset_closure (Or.inr (mem_range_self d)))
        (Subgroup.closure_mono (subset_union_left) hg)
    refine ⟨_,inv_mem hg',s,hs,(τ s)⁻¹ * (l₀ d * g * D t u), ⟨k,hk,?_⟩,by simp only [mul_inv_cancel_left,inv_mul_cancel_left]⟩
    have hd : FrameWignerCovariant b σ a (D t u)
        (framePhaseShear (frameModulationShift σ c v 0) * framePhaseScale t ht) := by
      have hm := frameWignerCovariant_modulation b σ a v 0 c
      rw [show (2 * Real.pi) • v = u from smul_inv_smul₀ (by positivity) _] at hm
      unfold D τ
      rw [dite_eq_left ht]
      exact hm.mul (frameWignerCovariant_dilation b σ a hσ t ht)
    have hh := ((frameWignerCovariant_levi b σ a ha d).mul hcov).mul hd
    rw [he] at hh
    have hs' := zero_lt_one.trans_le hs
    unfold τ
    rw [dite_eq_left hs']
    simpa using (frameWignerCovariant_dilation b σ a hσ s hs').inv.mul hh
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
