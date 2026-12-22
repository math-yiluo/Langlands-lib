import Langlands.Stabilization.Ordinary.Spectral.DiscretePowers

/-! # Restriction of the ordinary discrete trace by archimedean powers -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscretePowers

open DiscreteCoverage
universe w
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteComponent.haar DiscreteComponent.measurable DiscreteComponent.borel
  DiscreteComponent.prob DiscreteComponent.quotientMeasurable

attribute [local instance] componentAffineHom

local instance componentFintype (G : GlobalKGroup F) : Fintype G.Index := by
  let := G.finite
  exact Fintype.ofFinite _

variable {D : DiscreteSystem.{w} G} (L : D.Level) (t : ℝ) (r : Set (DiscreteClass G))

/-- The projected trace with the radius condition intersected with `r`
on each component of the unitary dual. -/
def selected (g : L.Tests) : ℂ :=
  ∑ i : G.Index, (D.component i).data.family.projected
    ((D.component i).data.atRadius t ∩ {π | (⟨i, π⟩ : DiscreteClass G) ∈ r})
    (D.component i).A.principal (D.component i).A.onKernel (D.component i).dg
    ((L.test i).lift (g i)).val (D.component i).dq

@[simp] theorem selected_enlarge {M : D.Level} (h : Refines L M) (g : L.Tests) :
    selected M t r (h.enlarge g) = selected L t r g := by
  unfold selected
  exact Finset.sum_congr rfl fun i _ => by rw [h.lift_enlarge]

private theorem sum_sigma {I : Type} [Fintype I] {S : I → Type*}
    (a : (Σ i, S i) → ℂ) (b : I → ℂ) (h : ∀ i, HasSum (fun j => a ⟨i, j⟩) (b i)) :
    HasSum a (∑ i, b i) := by
  refine (hasSum_fintype b).sigma_of_hasSum h (Summable.of_norm ?_)
  exact (summable_sigma_of_nonneg fun _ => norm_nonneg _).mpr
    ⟨fun i => (h i).summable.norm, (hasSum_fintype _).summable⟩

/-- The coefficients on the selected set are the original discrete coefficients. -/
theorem selected_expansion (g : L.Tests) (he : L.Estimated t g) :
    HasSum (fun π : {π : D.Support t // D.tag π ∈ r} =>
      aDisc D (D.tag π.val) * L.value (D.tag π.val) g) (selected L t r g) := by
  let S (i : G.Index) := (D.component i).data.family.centralSupport
    ((D.component i).data.atRadius t ∩ {π | (⟨i, π⟩ : DiscreteClass G) ∈ r})
    (D.component i).A.onKernel
  let e : (Σ i, S i) ≃ {π : D.Support t // D.tag π ∈ r} := {
    toFun := fun ⟨i, π⟩ =>
      ⟨⟨i, ⟨π.val, ⟨π.property.1.1.1, π.property.1.2⟩, π.property.2⟩⟩, π.property.1.1.2⟩
    invFun := fun π =>
      ⟨π.val.1, ⟨π.val.2.val, ⟨⟨π.val.2.property.1.1, π.property⟩, π.val.2.property.1.2⟩,
        π.val.2.property.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  apply (e.hasSum_iff (f := fun π => aDisc D (D.tag π.val) * L.value (D.tag π.val) g)).mp
  unfold selected
  refine sum_sigma _ _ fun i => ?_
  let C := D.component i
  exact (C.data.family.projected_expansion
    (C.data.atRadius t ∩ {π | (⟨i, π⟩ : DiscreteClass G) ∈ r})
    C.A.principal C.A.onKernel C.dg ((L.test i).lift (g i)).val C.dq C.A.central_kernel
    C.trivialOn C.right C.A.continuous_onKernel C.automorphic
    (C.data.family.estimated_subset _ _ Set.inter_subset_left _ (he i))).2

/-- A criterion on character values alone, allowing any sequence with a
common bound given by the initial values. -/
theorem selected_of_values (g : L.Tests) (he : L.Estimated t g)
    (u : ℕ → L.Tests) (hu : ∀ n, L.Estimated t (u n))
    (hb : ∀ n (π : D.Support t), ‖L.value (D.tag π) (u n)‖ ≤ ‖L.value (D.tag π) g‖)
    (ha : ∀ π : D.Support t, D.tag π ∈ r →
      Tendsto (fun n => L.value (D.tag π) (u n)) atTop (𝓝 (L.value (D.tag π) g)))
    (hz : ∀ π : D.Support t, D.tag π ∉ r →
      Tendsto (fun n => L.value (D.tag π) (u n)) atTop (𝓝 0)) :
    Tendsto (fun n => discreteAt D L t (u n)) atTop (𝓝 (selected L t r g)) := by
  have hu' (n : ℕ) := (discreteAt_expansion D L t (u n) (hu n)).tsum_eq.symm
  have hsel : selected L t r g =
      ∑' π, ({π : D.Support t | D.tag π ∈ r} : Set (D.Support t)).indicator
        (fun ρ => aDisc D (D.tag ρ) * L.value (D.tag ρ) g) π :=
    (selected_expansion L t r g he).tsum_eq.symm.trans
      (tsum_subtype {π : D.Support t | D.tag π ∈ r}
        (fun π => aDisc D (D.tag π) * L.value (D.tag π) g))
  simp_rw [hu', hsel]
  refine tendsto_tsum_of_dominated_convergence (discreteAt_summable_norm D L t g he)
    ?_ (Eventually.of_forall ?_)
  · intro π
    by_cases h : D.tag π ∈ r
    · rw [Set.indicator_of_mem (show π ∈ {π : D.Support t | D.tag π ∈ r} from h)]
      exact (ha π h).const_mul _
    · rw [Set.indicator_of_notMem (show π ∉ {π : D.Support t | D.tag π ∈ r} from h)]
      simpa only [mul_zero] using (hz π h).const_mul (aDisc D (D.tag π))
  · intro n π
    rw [norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb n π) (norm_nonneg _)

variable (P : Operators D) (β : D.Support t → ℂ)

/-- The scalar law on each irreducible occurring in the central support. -/
def ScalarLaw (P : Operators D) (t : ℝ) (β : D.Support t → ℂ) : Prop :=
  ∀ π : D.Support t,
    (D.component π.1).A.D.ArchScalar (P.op π.1) π.2.val.model.onSpace (β π)

theorem input_apply (f : Tuples L) (i : G.Index) :
    input L f i = atLevel (L.test i) (closed D i) (f i) := rfl

theorem transform_apply (n : ℕ) (f : Tuples L) (i : G.Index) :
    transform L P n f i =
      levelPower (L.test i) (arch L i) (closed D i) (P.preserves i) n (f i) := rfl

set_option maxHeartbeats 500000 in
theorem value_transform (f : Tuples L) (he : L.Estimated t (input L f))
    (hs : ScalarLaw P t β) (n : ℕ) (π : D.Support t) :
    L.value (D.tag π) (transform L P n f) = β π ^ n * L.value (D.tag π) (input L f) := by
  obtain ⟨i, π⟩ := π
  have ht := (D.component i).traceable t ((L.test i).lift (input L f i)) (he i) π
  rw [input_apply] at ht
  simp only [DiscreteSystem.Level.value, DiscreteSystem.tag, transform_apply, input_apply]
  exact (character_levelPower (L.test i) (arch L i) (closed D i) (P.preserves i)
    (D.component i).data.induction.hG (D.component i).dg (D.component i).compatible
    π.val π.property.2 (hs ⟨i, π⟩) n (f i) ht).2

theorem discrete_limit (f : Tuples L) (he : ∀ n, L.Estimated t (transform L P n f))
    (hs : ScalarLaw P t β)
    (hone : ∀ π, D.tag π ∈ r → L.value (D.tag π) (input L f) ≠ 0 → β π = 1)
    (hlt : ∀ π, D.tag π ∉ r → L.value (D.tag π) (input L f) ≠ 0 → ‖β π‖ < 1) :
    Tendsto (fun n => discreteAt D L t (transform L P n f)) atTop
      (𝓝 (selected L t r (input L f))) := by
  have he0 : L.Estimated t (input L f) := he 0
  have hv := value_transform L t P β f he0 hs
  refine selected_of_values L t r _ he0 _ he ?_ ?_ ?_
  · intro n π
    rw [hv, norm_mul, norm_pow]
    by_cases h : L.value (D.tag π) (input L f) = 0
    · simp [h]
    apply mul_le_of_le_one_left (norm_nonneg _)
    apply pow_le_one₀ (norm_nonneg _)
    by_cases hr : D.tag π ∈ r
    · simp [hone π hr h]
    · exact (hlt π hr h).le
  · intro π hr
    by_cases h : L.value (D.tag π) (input L f) = 0
    · simp [hv, h]
    · simp [hv, hone π hr h]
  · intro π hr
    by_cases h : L.value (D.tag π) (input L f) = 0
    · simp [hv, h]
    · simpa only [hv, zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hlt π hr h)).mul_const
          (L.value (D.tag π) (input L f))

/-- Start from any level test. For all sufficiently large sets of places
one refinement realizes the entire sequence and recovers the selected
trace of the original test in the limit. -/
theorem eventually_discrete_limit (g : L.Tests) (hs : ScalarLaw P t β)
    (hone : ∀ π, D.tag π ∈ r → L.value (D.tag π) g ≠ 0 → β π = 1)
    (hlt : ∀ π, D.tag π ∉ r → L.value (D.tag π) g ≠ 0 → ‖β π‖ < 1) :
    ∀ᶠ V : Finset (Place F) in atTop, ∃ M : D.Level, M.V = V ∧
      ∃ h : Refines L M, ∃ f : Tuples M, input M f = h.enlarge g ∧
        ((∀ n, M.Estimated t (transform M P n f)) →
          Tendsto (fun n => discreteAt D M t (transform M P n f)) atTop
            (𝓝 (selected L t r g))) := by
  filter_upwards [eventually_input L g] with V hV
  obtain ⟨M, hv, h, f, hf⟩ := hV
  refine ⟨M, hv, h, f, hf, fun he => ?_⟩
  rw [← selected_enlarge L t r h g, ← hf]
  apply discrete_limit M t r P β f he hs
  · simpa only [hf, h.value_enlarge] using hone
  · simpa only [hf, h.value_enlarge] using hlt

end Langlands.Stabilization.Ordinary.Spectral.DiscretePowers
