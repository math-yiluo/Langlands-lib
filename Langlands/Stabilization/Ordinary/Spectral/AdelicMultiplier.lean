import Langlands.Stabilization.Ordinary.Spectral.AdelicSlice
import Langlands.Stabilization.Ordinary.Spectral.TruncatedSelection

/-! # Multiplier realizations on adelic tuples and their infinitesimal slices -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500

open CategoryTheory AlgebraicGeometry Filter MeasureTheory
open scoped CategoryTheory.MonObj Topology
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis.OperatorIdeals Langlands.QuotientIntegration
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.AdelicDiscrete

open DiscreteCoverage DiscretePowers
universe w
variable {F : Type} [Field F] [NumberField F] {G : GlobalKGroup F}

attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar DiscreteComponent.measurable
  DiscreteComponent.borel DiscreteComponent.prob DiscreteComponent.quotientMeasurable
  CentralDatum.invariant CentralDatum.finite

variable {D : DiscreteSystem.{w} G} {t : ℝ} {β : D.Support t → ℂ}

/-- Two projected tuples related by a family of local operators on ambient
lifts, with specified scalars on the discrete support. -/
def Realizes (t : ℝ) (β : D.Support t → ℂ) (x y : Tests D) : Prop :=
  ∃ P : Operators D, ScalarLaw P t β ∧ ∀ i, ∃ f : (D.component i).A.D.ordinary.space,
    (D.component i).A.project ((D.component i).A.D.toNormOne f) = (x i).val ∧
    (D.component i).A.project ((D.component i).A.D.toNormOne ((P.preserves i).action f)) = (y i).val

/-- One realization, using the linear sections of restriction and projection. -/
def action (P : Operators D) : Module.End ℂ (Tests D) :=
  LinearMap.piMap fun i => (D.component i).A.projectedAction (P.preserves i)

theorem realizes_action (P : Operators D) (hs : ScalarLaw P t β) (x : Tests D) :
    Realizes t β x (action P x) := by
  refine ⟨P, hs, fun i => ⟨(D.component i).A.D.liftNormOne (sectionMap D i (x i)), ?_, rfl⟩⟩
  rw [TestCompacts.toNormOne_liftNormOne, project_sectionMap]

/-- The same relation holds for the finite-level construction, with its
own choice of ambient lifts. -/
theorem realizes_transform (P : Operators D) (hs : ScalarLaw P t β) (M : D.Level) (f : Tuples M) :
    Realizes t β (extend M (input M f)) (extend M (transform M P 1 f)) := by
  refine ⟨P, hs, fun i => ⟨(f i).val, ?_, ?_⟩⟩
  · exact (adelic_transform M P 0 f i).symm
  · have h := (adelic_transform M P 1 f i).symm
    rw [pow_one] at h
    exact h

variable (L : D.Level) (he : ∀ M, Refines L M → ∀ f, M.Estimated t f)

include he in
theorem traceable (x : Tests D) (π : D.Support t) :
    π.2.val.Traceable (D.component π.1).dg (sectionMap D π.1 (x π.1)).val := by
  obtain ⟨_, M, _, h, f, rfl⟩ := (eventually_range L x).exists
  exact (D.component π.1).traceable t ((M.test π.1).lift (f π.1)) (he M h f π.1) π.2

variable {x y : Tests D}

private theorem character_lifts {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffine H.X.left]
    [LocallyOfFiniteType H.X.hom] (A : CentralDatum F H)
    {T : (InfiniteAdelicGroupPoints F H → ℂ) →ₗ[ℂ] (InfiniteAdelicGroupPoints F H → ℂ)}
    (hT : A.D.PreservesArch T) (hH : IsConnectedReductive H)
    (m : Measure (normOneSubgroup F H)) [m.IsHaarMeasure]
    [MeasurableSpace (LeftQuotient (CentralFibre.kernel A.Z))]
    {ν : Measure (LeftQuotient (CentralFibre.kernel A.Z))}
    (hν : IsCompatible (CentralFibre.kernel A.Z) m A.dz ν)
    (π : UnitaryClass.{0,0} (normOneSubgroup F H)) (hχ : π.HasCharacter A.onKernel)
    {c : ℂ} (hs : A.D.ArchScalar T π.model.onSpace c) (f : A.D.ordinary.space)
    (a b : A.D.normOne) (ht : π.Traceable m a.val)
    (hx : A.project (A.D.toNormOne f) = A.project a)
    (hy : A.project b = A.project (A.D.toNormOne (hT.action f))) :
    π.character m b.val = c * π.character m a.val := by
  have hi := integrated_restrict_pow (A := A) hT hH m π.model hs 1 f
  rw [pow_one, pow_one, A.integrated_congr m hν π hχ hx] at hi
  unfold UnitaryClass.character
  rw [A.integrated_congr m hν π hχ hy, hi, operatorTrace_smul _ _ ht]

set_option maxHeartbeats 600000 in
include he in
theorem Realizes.character_eq (h : Realizes t β x y) (π : D.Support t) :
    character D (D.tag π) y = β π * character D (D.tag π) x := by
  obtain ⟨P, hs, hf⟩ := h
  obtain ⟨i, π⟩ := π
  obtain ⟨f, hx, hy⟩ := hf i
  exact character_lifts (D.component i).A (P.preserves i) (D.component i).data.induction.hG
    (D.component i).dg (D.component i).compatible π.val π.property.2 (hs ⟨i, π⟩) f
    (sectionMap D i (x i)) (sectionMap D i (y i)) (traceable L he x ⟨i, π⟩)
    (hx.trans (project_sectionMap D i (x i)).symm)
    ((project_sectionMap D i (y i)).trans hy.symm)

variable {Ω : Type*} (c : ∀ i, InfChar D i → Ω) {b : Ω → ℂ}

/-- The multiplier acts by a single scalar on every slice even if the
component parameters are mapped many-to-one into the common label space. -/
theorem Realizes.slice_eq (h : Realizes t (fun π => b (label c π)) x y) (ω : Ω) :
    ordinarySlice L he c ω y = b ω * ordinarySlice L he c ω x := by
  change selectedValue D t (fibre c ω) y = b ω * selectedValue D t (fibre c ω) x
  rw [selectedValue, selectedValue, ← tsum_mul_left]
  apply tsum_congr
  intro π
  rw [h.character_eq L he π.val, (mem_fibre c π.val ω).mp π.property]
  exact mul_left_comm _ _ _

open Multiplier
variable {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
  (Z : Representatives ρ Ω) {r k : ℝ} {ω : Ω} {hω : ∀ v, (Z.z ω v).re ≤ r * ‖v‖}
  (A : Selection (Z.point ω r hω) k)

/-- A summable slice expansion suffices for the limit. Only the nonzero
original slices need a strip bound. -/
theorem limit_of_slices (d : Ω → ℂ) (hd : Summable d)
    (hb : ∀ κ, d κ ≠ 0 → ∀ v, (Z.z κ v).re ≤ r * ‖v‖)
    (u : ℕ → ℂ) (hu : ∀ n, 0 < n →
      HasSum (fun κ => laplace (A.power n) (Z.z κ) * d κ) (u n)) :
    Tendsto u atTop (𝓝 (d ω)) := by
  classical
  have hlim : Tendsto (fun n : ℕ => ∑' κ, laplace A.a (Z.z κ) ^ n * d κ) atTop
      (𝓝 (∑' κ, if κ = ω then d κ else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hd.norm ?_ (Eventually.of_forall ?_)
    · intro κ
      by_cases h : κ = ω
      · have hone : laplace A.a (Z.z ω) = 1 := A.one
        simp [h, hone]
      by_cases hz : d κ = 0
      · simp [h, hz]
      have hlt : ‖laplace A.a (Z.z κ)‖ < 1 :=
        A.lt (Z.point κ r (hb κ hz)) fun heq => h (Z.eq_of_orbit heq)
      simpa [h] using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hlt).mul_const (d κ)
    · intro n κ
      change ‖laplace A.a (Z.z κ) ^ n * d κ‖ ≤ ‖d κ‖
      by_cases hz : d κ = 0
      · simp [hz]
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (A.le (Z.point κ r (hb κ hz))))
  rw [tsum_ite_eq] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  simpa only [A.scalar n hn] using (hu n hn).tsum_eq

/-- Realizations at different powers may use unrelated choices of lifts. -/
theorem ordinary_limit (x : Tests D) (u : ℕ → Tests D)
    (hb : ∀ κ, ordinarySlice L he c κ x ≠ 0 → ∀ v, (Z.z κ v).re ≤ r * ‖v‖)
    (hu : ∀ n, 0 < n →
      Realizes t (fun π => laplace (A.power n) (Z.z (label c π))) x (u n)) :
    Tendsto (fun n => distribution L he (u n)) atTop (𝓝 (ordinarySlice L he c ω x)) := by
  refine limit_of_slices Z A _ (hasSum_ordinarySlice L he c x).summable hb _ ?_
  intro n hn
  exact (hasSum_ordinarySlice L he c (u n)).congr_fun fun κ =>
    ((hu n hn).slice_eq L he c (b := fun τ => laplace (A.power n) (Z.z τ)) κ).symm

end Langlands.Stabilization.Ordinary.Spectral.AdelicDiscrete
