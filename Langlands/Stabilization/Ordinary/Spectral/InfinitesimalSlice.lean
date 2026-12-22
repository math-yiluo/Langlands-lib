import Langlands.Stabilization.Ordinary.Spectral.DiscreteLimit

/-! # Grouping the ordinary discrete trace by infinitesimal character -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscretePowers

universe w
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  componentAffineHom

variable (D : DiscreteSystem.{w} G)

/-- Characters of the enveloping centre in the archimedean model used by
the component's discrete trace. -/
abbrev InfChar (i : G.Index) := TwistedDiscrete.CanonicalInfinitesimalCharacter
  F (G.component i).G (D.component i).data.induction.hsmooth

variable {D} {t : ℝ} {Ω : Type*}

/-- Every class of the support has a unique infinitesimal character. -/
def infinitesimal (π : D.Support t) : InfChar D π.1 :=
  Classical.choose π.2.property.1.1

theorem has_infinitesimal (π : D.Support t) :
    π.2.val.HasInfinitesimal (D.component π.1).data.induction.hG (infinitesimal π) :=
  (Classical.choose_spec π.2.property.1.1).1

theorem radius_infinitesimal (π : D.Support t) :
    infinitesimalRadius F (G.component π.1).G (D.component π.1).data.induction.hsmooth
      (D.component π.1).data.frame (infinitesimal π) = t :=
  (Classical.choose_spec π.2.property.1.1).2

variable (c : ∀ i, InfChar D i → Ω)

/-- The map `c` takes the component characters to a common parameter space. -/
def fibre (ω : Ω) : Set (DiscreteClass G) :=
  {π | ∃ ν : InfChar D π.1,
    π.2.HasInfinitesimal (D.component π.1).data.induction.hG ν ∧ c π.1 ν = ω}

def label (π : D.Support t) : Ω := c π.1 (infinitesimal π)

theorem mem_fibre (π : D.Support t) (ω : Ω) :
    D.tag π ∈ fibre c ω ↔ label c π = ω := by
  simp only [DiscreteSystem.tag, fibre, Set.mem_ofPred_eq, label]
  constructor
  · rintro ⟨ν, hν, hω⟩
    have h := UnitaryClass.HasInfinitesimal.unique (D.component π.1).data.induction.hG
      (has_infinitesimal π) hν
    exact (congrArg (c π.1) h).trans hω
  · exact fun h => ⟨_, has_infinitesimal π, h⟩

variable (L : D.Level) (t : ℝ)

/-- The contribution of a given infinitesimal parameter at radius `t`. -/
def slice (g : L.Tests) (ω : Ω) : ℂ := selected L t (fibre c ω) g

theorem hasSum_slice (g : L.Tests) (he : L.Estimated t g) :
    HasSum (slice c L t g) (discreteAt D L t g) := by
  let Y (ω : Ω) := {π : D.Support t // D.tag π ∈ fibre c ω}
  let e : (Σ ω, Y ω) ≃ D.Support t := {
    toFun := fun a => a.2.val
    invFun := fun π => ⟨label c π, ⟨π, (mem_fibre c π _).mpr rfl⟩⟩
    left_inv := by
      rintro ⟨ω, π, hπ⟩
      obtain rfl := (mem_fibre c π ω).mp hπ
      rfl
    right_inv := fun _ => rfl }
  have h := (e.hasSum_iff (f := fun π => aDisc D (D.tag π) * L.value (D.tag π) g)).mpr
    (discreteAt_expansion D L t g he)
  exact h.sigma fun ω => selected_expansion L t (fibre c ω) g he

theorem slice_eq_zero_of_radius (g : L.Tests) (he : L.Estimated t g)
    (height : Ω → ℝ) (hc : ∀ i ν, height (c i ν) =
      infinitesimalRadius F (G.component i).G (D.component i).data.induction.hsmooth
        (D.component i).data.frame ν)
    (ω : Ω) (hω : height ω ≠ t) : slice c L t g ω = 0 := by
  unfold slice
  rw [← (selected_expansion L t (fibre c ω) g he).tsum_eq]
  have : IsEmpty {π : D.Support t // D.tag π ∈ fibre c ω} := by
    refine ⟨fun π => hω ?_⟩
    rw [← (mem_fibre c π.val ω).mp π.property, label, hc, radius_infinitesimal]
  simp

variable (P : Operators D) (b : Ω → ℂ)

/-- An archimedean scalar depending on the common parameter acts by that
same scalar on the whole contribution, including possible cancellations. -/
theorem slice_transform (f : Tuples L) (he : L.Estimated t (input L f))
    (hs : ScalarLaw P t (fun π => b (label c π))) (n : ℕ)
    (hn : L.Estimated t (transform L P n f)) (ω : Ω) :
    slice c L t (transform L P n f) ω = b ω ^ n * slice c L t (input L f) ω := by
  have h₁ := selected_expansion L t (fibre c ω) (transform L P n f) hn
  have h₂ := (selected_expansion L t (fibre c ω) (input L f) he).mul_left (b ω ^ n)
  unfold slice
  apply h₁.unique
  convert h₂ using 1
  funext π
  rw [value_transform L t P _ f he hs n π.val, (mem_fibre c π.val ω).mp π.property]
  exact mul_left_comm _ _ _

/-- Any uniform support restriction on the original slices persists for
every multiplier and exponent satisfying the scalar and estimate hypotheses. -/
theorem slice_support (f : Tuples L) (he : L.Estimated t (input L f))
    (hs : ScalarLaw P t (fun π => b (label c π))) (n : ℕ)
    (hn : L.Estimated t (transform L P n f)) :
    Function.support (slice c L t (transform L P n f)) ⊆
      Function.support (slice c L t (input L f)) := by
  intro ω h hz
  exact h (by rw [slice_transform c L t P b f he hs n hn, hz, mul_zero])

theorem slice_limit (f : Tuples L) (he : ∀ n, L.Estimated t (transform L P n f))
    (hs : ScalarLaw P t (fun π => b (label c π))) (ω : Ω) (hone : b ω = 1)
    (hlt : ∀ κ ≠ ω, slice c L t (input L f) κ ≠ 0 → ‖b κ‖ < 1) :
    Tendsto (fun n => discreteAt D L t (transform L P n f)) atTop
      (𝓝 (slice c L t (input L f) ω)) := by
  classical
  let a := slice c L t (input L f)
  have he0 : L.Estimated t (input L f) := he 0
  have hsum := (hasSum_slice c L t _ he0).summable.norm
  have hseq (n : ℕ) : discreteAt D L t (transform L P n f) = ∑' κ, b κ ^ n * a κ := by
    rw [← (hasSum_slice c L t _ (he n)).tsum_eq]
    exact tsum_congr (slice_transform c L t P b f he0 hs n (he n))
  have hlim : Tendsto (fun n : ℕ => ∑' κ, b κ ^ n * a κ) atTop
      (𝓝 (∑' κ, if κ = ω then a κ else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hsum ?_ (Eventually.of_forall ?_)
    · intro κ
      by_cases h : κ = ω
      · simp [h, hone]
      by_cases hz : a κ = 0
      · simp [h, hz]
      simpa [h] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hlt κ h hz)).mul_const (a κ)
    · intro n κ
      change ‖b κ ^ n * a κ‖ ≤ ‖a κ‖
      by_cases hz : a κ = 0
      · simp [hz]
      rw [norm_mul, norm_pow]
      apply mul_le_of_le_one_left (norm_nonneg _)
      apply pow_le_one₀ (norm_nonneg _)
      by_cases h : κ = ω
      · simp [h, hone]
      exact (hlt κ h hz).le
  simp_rw [hseq]
  rw [tsum_ite_eq] at hlim
  exact hlim

end Langlands.Stabilization.Ordinary.Spectral.DiscretePowers
