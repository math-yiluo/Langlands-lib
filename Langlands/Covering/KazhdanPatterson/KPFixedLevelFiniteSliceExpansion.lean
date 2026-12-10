import Langlands.Covering.KazhdanPatterson.KPFiniteSliceExpansion

/-! # Finite-slice expansion at a fixed character and level -/

noncomputable section

open Filter Matrix NumberField Set Topology
open Langlands.Analysis
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u v

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}
  {A : Type v} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "p∞" => MonoidHom.comp
  (ContinuousMonoidHom.toMonoidHom (AdelicGL.infinite K r)) (kpNumberFieldAdelicProjection D)
local notation "E∞" => kpPureArchimedeanSubgroup D

variable [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))

private local instance : TopologicalSpace E := D.adelicTopology

/-- A fixed linear combination of test-section evaluations recovers each coefficient
in a simultaneous finite-slice expansion. -/
def kpFixedLevelFiniteSliceCoefficients {m : ℕ} (x : Fin m → E∞) (test : Fin m → E → ℂ)
    (C : Matrix (Fin m) (Fin m) ℂ) (b : E) (j : Fin m) : ℂ :=
  ∑ i, C j i * test i ((x i).val * b)

/-- For a fixed inducing character and level, the coefficients expressing a purely finite
right slice as a sum of representative slices depend on the finite argument alone. They
are fixed linear combinations of evaluations of test sections at archimedean points. -/
theorem exists_kpFixedLevelFiniteSliceExpansion [Finite A]
    (c : ℤ) (σ : RationalGL K r →* E)
    (hσ : ∀ γ, p (σ γ) = AdelicGL.rational K r γ) (hr : 0 < r)
    (hA : ∀ a : A, a ^ n = 1) (ω : kpPowerCenterPreimage D c →* ℂˣ)
    (J : Subgroup E) (hJ : ∀ᶠ k in 𝓝 (1 : E), p∞ k = 1 → k ∈ J) :
    ∃ (m : ℕ) (t : Fin m → E) (x : Fin m → E∞) (test : Fin m → E → ℂ)
      (C : Matrix (Fin m) (Fin m) ℂ),
      (∀ j, p∞ (t j) = 1) ∧
      (∀ i, test i ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω ∧
        ∀ (k : J) g, test i (g * k.val) = test i g) ∧
      ∀ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
        (∀ (k : J) g, f (g * k.val) = f g) →
        ∀ b : E, p∞ b = 1 → ∀ a : E∞,
          f (a.val * b) = ∑ j, kpFixedLevelFiniteSliceCoefficients D x test C b j * f (a.val * t j) := by
  classical
  let S := { f : E → ℂ // f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω ∧
    ∀ (k : J) g, f (g * k.val) = f g }
  let R := kpFiniteSliceRepresentatives D hOpen hπ c σ hσ hr hA ω J hJ
  let g (i : R.val) (y : E∞ × S) : ℂ := y.2.val (y.1.val * i.val)
  obtain ⟨κ, s, hinj, hspan, hind⟩ := exists_linearIndependent' ℂ g
  let _ : Finite κ := Finite.of_injective s hinj
  let e := Finite.equivFin κ
  let t (j : Fin (Nat.card κ)) : E := (s (e.symm j)).val
  let G (j : Fin (Nat.card κ)) (y : E∞ × S) : ℂ := y.2.val (y.1.val * t j)
  have hrange : range G = range (g ∘ s) := by
    change range ((g ∘ s) ∘ e.symm) = _
    rw [range_comp, e.symm.surjective.range_eq, image_univ]
  obtain ⟨x, hx⟩ := exists_profileMatrix_det_ne_zero G (hind.comp e.symm e.symm.injective)
  let M := profileMatrix x G
  refine ⟨Nat.card κ, t, fun i => (x i).1, fun i => (x i).2.val,
    M.det⁻¹ • M.adjugate, fun j => R.property.1 _ (s (e.symm j)).property,
    fun i => (x i).2.property, ?_⟩
  intro f hf hfix b hb a
  obtain ⟨k, hk, c₀, hk₀⟩ := R.property.2 b hb
  let B (y : E∞ × S) : ℂ := y.2.val (y.1.val * b)
  have hB : B = (c₀ : ℂ) • g ⟨k, hk⟩ := by
    funext y
    exact hk₀ y.2.val y.2.property.1 y.2.property.2 y.1.val y.1.property
  have hmem : B ∈ Submodule.span ℂ (range G) := by
    rw [hrange, hspan, hB]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self (⟨k, hk⟩ : R.val)))
  obtain ⟨c', hc'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
  have hx' : M.det ≠ 0 := hx
  have heval : (fun i => B (x i)) = M *ᵥ c' := by
    rw [show M = profileMatrix x G from rfl, profileMatrix_mulVec]
    funext i
    simpa only [Fintype.linearCombination_apply] using (congrFun hc' (x i)).symm
  have hc : (M.det⁻¹ • M.adjugate) *ᵥ (fun i => B (x i)) = c' := by
    rw [heval, mulVec_mulVec, smul_mul, adjugate_mul, smul_smul, inv_mul_cancel₀ hx',
      one_smul, one_mulVec]
  simpa only [B, G, ← hc, kpFixedLevelFiniteSliceCoefficients, mulVec, dotProduct,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    using (congrFun hc' (a, (⟨f, hf, hfix⟩ : S))).symm

end Langlands.KazhdanPatterson
