import Langlands.Global.HermitianAdelicDilation

/-! # Reduction of the adelic frame comparison to a compact family -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open MeasureTheory MeasureTheory.Measure Module Set
open Langlands.Shimura
open scoped TensorProduct ENNReal ContDiff Topology

namespace Langlands.Global.WeilSiegel

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "X" => (A × A × A)
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
local notation "Xf" => (Bf × Bf × Bf)

private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : MeasurableSpace Aˣ := borel _
private local instance : BorelSpace Aˣ := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : MeasurableSpace Bf := borel _

variable (a : rationalLevels σ)
variable (dx : Measure (ℝ ⊗[ℚ] B)) (dw : Measure σ.realSkew) (dy : Measure (ℝ ⊗[ℚ] B)ˣ)
    (L : Submodule ℤ B)
    (ν : rationalLevels σ → Measure ((Af ⊗[ℚ] B) × (Af ⊗[ℚ] B) × (Af ⊗[ℚ] B)))
    (m : rationalLevels σ → ℝ) (c : ℝ)

/-- The weighted orbital sum minus the constant-weight sum, evaluated on an adelic test. -/
def adelicFrameDiscrepancy (Φ : X × Xf → ℂ) : ℂ :=
  (∫ p, Φ p ∂adelicFrameMeasure σ a dx dw dy ν m) -
    ∫ p, Φ p ∂adelicFrameMeasure σ a dx dw dy ν (fun _ => c)

variable {G : Type*} [TopologicalSpace G] [LocallyCompactSpace G]

/-- Near each parameter, allow one finite box and a continuously varying real
Schwartz function to dominate the adelic test in absolute value. -/
def LocallyFrameBoxDominated (F : G → X × Xf → ℂ) (C : Set G) : Prop :=
  ∀ k ∈ C, ∃ U : Set G, IsOpen U ∧ k ∈ U ∧ ∃ P : Submodule ℤ B,
    Submodule.IsLattice ℚ P ∧ ∃ f : G → SchwartzMap X ℂ, ContinuousOn f U ∧
      ∀ g ∈ U, ∀ p, ‖F g p‖ ≤ ‖frameBoxTest P (f g) p‖

variable [IsSimpleRing B] [dx.IsAddHaarMeasure] [dw.IsAddHaarMeasure] [dy.IsHaarMeasure]
    [∀ i, SFinite (ν i)]
    (hσ : σ.IsSecondKind)
    (hν : ∀ i, ∀ᵐ x ∂ν i, finiteFrameValue σ a x = finiteLevel σ i)
    (hg : ∀ P : Submodule ℤ B, Submodule.IsLattice ℚ P →
      (frameMeasureSum σ a dx dw dy P ν m).HasTemperateGrowth)
    (hg' : ∀ P : Submodule ℤ B, Submodule.IsLattice ℚ P →
      (frameMeasureSum σ a dx dw dy P ν (fun _ => c)).HasTemperateGrowth)

include hσ hν hg hg' in
/-- Uniformity over a compact parameter set and all large dilations.
The lattice can vary from one neighborhood to the next. -/
theorem adelicFrameDiscrepancy_bound_on_compact (F : G → X × Xf → ℂ)
    (C : Set G) (hC : IsCompact C) (hF : LocallyFrameBoxDominated F C) :
    ∃ M : ℝ, ∀ g ∈ C, ∀ t : ℝ, 1 ≤ t →
      ‖adelicFrameDiscrepancy σ a dx dw dy ν m c (adelicFrameDilation σ t (F g))‖ ≤ M := by
  refine hC.induction_on (p := fun S => ∃ M : ℝ, ∀ g ∈ S, ∀ t : ℝ, 1 ≤ t →
    ‖adelicFrameDiscrepancy σ a dx dw dy ν m c (adelicFrameDilation σ t (F g))‖ ≤ M)
    ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro S T hST ⟨M, hM⟩
    exact ⟨M, fun g h => hM g (hST h)⟩
  · rintro S T ⟨M, hM⟩ ⟨N, hN⟩
    refine ⟨max M N, fun g h t ht => ?_⟩
    rcases h with h | h
    · exact (hM g h t ht).trans (le_max_left _ _)
    · exact (hN g h t ht).trans (le_max_right _ _)
  · intro k hk
    obtain ⟨U, hU, hku, P, hP, f, hf, h⟩ := hF k hk
    obtain ⟨V, hV, hkv, hVU⟩ := exists_compact_subset hU hku
    have hK := hV.image_of_continuousOn (hf.mono hVU)
    obtain ⟨M, hM⟩ := adelicFrameDilation_bound σ a dx dw dy P ν m hσ hν (hg P hP) _ hK
    obtain ⟨N, hN⟩ := adelicFrameDilation_bound σ a dx dw dy P ν (fun _ => c) hσ hν (hg' P hP) _ hK
    refine ⟨V, mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.mp hkv),
      M + N, fun g hgv t ht => ?_⟩
    exact (norm_sub_le _ _).trans (add_le_add
      (hM (f g) (mem_image_of_mem f hgv) (F g) (h g (hVU hgv)) t ht)
      (hN (f g) (mem_image_of_mem f hgv) (F g) (h g (hVU hgv)) t ht))

variable [Group G]

omit [TopologicalSpace G] [LocallyCompactSpace G] in
private theorem left_invariant_closure (f : G → ℝ) (S : Set G)
    (hf : ∀ s ∈ S, ∀ g, f (s * g) = f g) : ∀ s ∈ Subgroup.closure S, ∀ g, f (s * g) = f g := by
  let H : Subgroup G := {
    carrier := {s | ∀ g, f (s * g) = f g}
    one_mem' := fun g => by simp
    mul_mem' := fun {s t} hs ht g => by rw [mul_assoc, hs, ht]
    inv_mem' := fun {s} hs g => by simpa using (hs (s⁻¹ * g)).symm }
  exact fun _ hs => ((Subgroup.closure_le _).mpr (show S ⊆ H from fun s h => hf s h)) hs

include hσ hν hg hg' in
/-- A reduction criterion for mass comparison. It is enough to cover the
modulation and dilation parameters by left translates of the large-scale region.
The generators need only preserve the absolute value of the discrepancy. -/
theorem masses_eq_of_frameReduction [hL : Submodule.IsLattice ℚ L]
    (h1 : (1 : B) ∈ L) (ha : (1, 0, 0) ∈ (ν a).support) (hz : (0, 1, 0) ∈ (ν 0).support)
    (hfa : ν a (frameBox L) ≠ ⊤) (hfz : ν 0 (frameBox L) ≠ ⊤)
    (hm : ∀ i, 0 ≤ m i) (hc : 0 ≤ c)
    (S C : Set G) (hC : IsCompact C) (τ : ℝ → G) (b : ℝˣ → Dual ℝ A → G)
    (hcover : ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u, ∃ γ ∈ Subgroup.closure S,
      ∃ r : ℝ, 1 ≤ r ∧ ∃ k ∈ C, b t u = γ * (τ r * k))
    (F : SchwartzMap X ℂ → G → X × Xf → ℂ)
    (hF : ∀ φ, LocallyFrameBoxDominated (F φ) C)
    (hb : ∀ φ, ∀ t : ℝˣ, 0 < (t : ℝ) → ∀ u, F φ (b t u) = frameBoxTest L (frameAction σ a t u φ))
    (hτ : ∀ φ r, 1 ≤ r → ∀ k ∈ C, ∃ z : ℂ, ‖z‖ = 1 ∧
      F φ (τ r * k) = z • adelicFrameDilation σ r (F φ k))
    (hinv : ∀ φ, ∀ s ∈ S, ∀ g,
      ‖adelicFrameDiscrepancy σ a dx dw dy ν m c (F φ (s * g))‖ =
        ‖adelicFrameDiscrepancy σ a dx dw dy ν m c (F φ g)‖) : m a = c ∧ m 0 = c := by
  refine masses_eq_of_adelicFrameMeasure σ a dx dw dy L ν m c hσ h1 hν ha hz hfa hfz hm hc
    (hg L hL) (hg' L hL) ?_
  intro φ
  obtain ⟨M, hM⟩ := adelicFrameDiscrepancy_bound_on_compact σ a dx dw dy ν m c hσ hν hg hg'
    (F φ) C hC (hF φ)
  refine ⟨M, fun t ht u => ?_⟩
  change ‖adelicFrameDiscrepancy σ a dx dw dy ν m c (frameBoxTest L (frameAction σ a t u φ))‖ ≤ M
  obtain ⟨γ, hγ, r, hr, k, hk, he⟩ := hcover t ht u
  obtain ⟨z, hz', hphase⟩ := hτ φ r hr k hk
  have hleft := left_invariant_closure
    (fun g => ‖adelicFrameDiscrepancy σ a dx dw dy ν m c (F φ g)‖) S (hinv φ) γ hγ (τ r * k)
  rw [← hb φ t ht u, he, hleft, hphase]
  simp only [adelicFrameDiscrepancy, Pi.smul_apply, integral_smul, ← smul_sub, norm_smul, hz', one_mul]
  exact hM k hk r hr

end Langlands.Global.WeilSiegel
