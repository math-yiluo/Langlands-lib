import Langlands.Shimura.PEL.HarrisKottwitzFiniteScaleTwist
import Langlands.Shimura.Unitary.KottwitzSplitChartHeckeIdentification

/-! # Integration of the finite Hecke test -/

noncomputable section

open MeasureTheory Langlands.HarishChandraSchwartz

set_option autoImplicit false

namespace Langlands.Shimura.LevelHecke

variable {G : Type*} [Group G] {K : Subgroup G}

/-- Evaluate a level Hecke element on the coset of a group element. -/
def toComplexFunction (a : LevelHeckeAlgebra ℂ K) (g : G) : ℂ :=
  a.val (g : G ⧸ K)

theorem isBiInvariant_toComplexFunction (a : LevelHeckeAlgebra ℂ K) :
    IsBiInvariant K (toComplexFunction a) := by
  intro k hk l hl g
  have hr : ((k * g : G) : G ⧸ K) = (k * g * l : G) :=
    QuotientGroup.eq.mpr (by simpa only [inv_mul_cancel_left] using hl)
  have h := congrArg (fun b : G ⧸ K →₀ ℂ => b (g : G ⧸ K))
    (a.property ⟨k⁻¹, K.inv_mem hk⟩)
  change Induction.permutation ℂ G (G ⧸ K) ℂ k⁻¹ a.val (g : G ⧸ K) =
    a.val (g : G ⧸ K) at h
  rw [Induction.permutation_apply, inv_inv, MulAction.Quotient.smul_mk, smul_eq_mul] at h
  unfold toComplexFunction
  rw [← hr]
  exact h

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem isLocallyConstant_toComplexFunction (hK : IsOpen (K : Set G))
    (a : LevelHeckeAlgebra ℂ K) : IsLocallyConstant (toComplexFunction a) := by
  let : DiscreteTopology (G ⧸ K) := QuotientGroup.discreteTopology hK
  exact (IsLocallyConstant.of_discrete (⇑a.val)).comp_continuous
    QuotientGroup.continuous_mk

theorem hasCompactSupport_toComplexFunction [T2Space G] (hK : IsCompact (K : Set G))
    (a : LevelHeckeAlgebra ℂ K) : HasCompactSupport (toComplexFunction a) := by
  classical
  refine KottwitzLocal.hasCompactSupport_of_finite_translates hK
    (a.val.support.image Quotient.out) (toComplexFunction a) fun g hg => ?_
  let q : G ⧸ K := QuotientGroup.mk g
  have hq : q ∈ a.val.support := Finsupp.mem_support_iff.mpr hg
  exact ⟨q.out, Finset.mem_image_of_mem _ hq, QuotientGroup.eq.mp (QuotientGroup.out_eq' q)⟩

variable [MeasurableSpace G] [BorelSpace G]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]

/-- Integrating the Hecke function against a right-level-invariant vector-valued
function is a finite sum over the supporting cosets when the level has volume one. -/
theorem integral_toComplexFunction_smul (hK : IsOpen (K : Set G))
    (μ : Measure G) [μ.IsMulLeftInvariant] (hμ : μ (K : Set G) = 1)
    (a : LevelHeckeAlgebra ℂ K) (F : G → W)
    (hF : ∀ g, ∀ k ∈ K, F (g * k) = F g) :
    ∫ g, toComplexFunction a g • F g ∂μ =
      ∑ q ∈ a.val.support, a.val q • F q.out := by
  classical
  let S (q : G ⧸ K) : Set G := {g | q.out⁻¹ * g ∈ K}
  have hS (q : G ⧸ K) : MeasurableSet (S q) :=
    (hK.preimage (continuous_const.mul continuous_id)).measurableSet
  have hSμ (q : G ⧸ K) : μ (S q) = 1 :=
    (measure_preimage_mul μ q.out⁻¹ K).trans hμ
  have hmem (q : G ⧸ K) (g : G) : g ∈ S q ↔ (g : G ⧸ K) = q := by
    change q.out⁻¹ * g ∈ K ↔ (g : G ⧸ K) = q
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
    exact eq_comm
  have hfun : (fun g => toComplexFunction a g • F g) =
      fun g => ∑ q ∈ a.val.support, (S q).indicator (fun _ => a.val q • F q.out) g := by
    funext g
    rw [Finset.sum_eq_single (g : G ⧸ K)]
    · have hg : g ∈ S (g : G ⧸ K) := (hmem (g : G ⧸ K) g).mpr rfl
      rw [Set.indicator_of_mem hg]
      congr 1
      have h := hF (g : G ⧸ K).out ((g : G ⧸ K).out⁻¹ * g) hg
      rwa [mul_inv_cancel_left] at h
    · intro q _ hq
      exact Set.indicator_of_notMem (fun h => hq ((hmem q g).mp h).symm) _
    · intro hg
      simp only [Finsupp.notMem_support_iff.mp hg, zero_smul, Set.indicator_zero]
  rw [hfun, integral_finsetSum]
  · refine Finset.sum_congr rfl fun q _ => ?_
    rw [integral_indicator (hS q), setIntegral_const, measureReal_def, hSμ, ENNReal.toReal_one,
      one_smul]
  · intro q _
    exact (integrableOn_const (by rw [hSμ]; exact ENNReal.one_ne_top)).integrable_indicator (hS q)

/-- For a fixed vector the integral gives the algebraic Hecke action, even when
the representation is carried into the Hilbert space by an algebraic linear map. -/
theorem integral_toComplexFunction_smul_apply {U : Type*} [AddCommGroup U] [Module ℂ U]
    (hK : IsOpen (K : Set G)) (μ : Measure G) [μ.IsMulLeftInvariant]
    (hμ : μ (K : Set G) = 1) (a : LevelHeckeAlgebra ℂ K) (π : Representation ℂ G U)
    (j : U →ₗ[ℂ] W) (v : Langlands.fixedVectors π K) :
    ∫ g, toComplexFunction a g • j (π g v) ∂μ =
      j ((a • v : Langlands.fixedVectors π K) : U) := by
  rw [integral_toComplexFunction_smul hK μ hμ a (fun g => j (π g v))]
  · let b : HeckeSpace ℂ K K := a
    change ∑ q ∈ b.val.support, b.val q • j (π q.out v) = j (heckeAct π K K b v : U)
    rw [heckeAct_apply, Finsupp.sum, map_sum]
    exact Finset.sum_congr rfl fun q _ => (j.map_smul _ _).symm
  · intro g k hk
    have hv : π k v = v := v.property ⟨k, hk⟩
    rw [map_mul, Module.End.mul_apply, hv]

end Langlands.Shimura.LevelHecke

namespace Langlands.Shimura.KottwitzGlobal

open LevelHecke Langlands.Representation

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  (σ : AlgebraInvolution ℚ A)

/-- The finite scale weight in the normalized adelic test cancels the scale
twist of the finite representation before applying the level Hecke element. -/
theorem integral_finiteWeightedHecke_smul_apply
    {K : Subgroup σ.FiniteAdelicPoints}
    [MeasurableSpace σ.FiniteAdelicPoints] [BorelSpace σ.FiniteAdelicPoints]
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    {U : Type*} [AddCommGroup U] [Module ℂ U]
    (hK : IsOpen (K : Set σ.FiniteAdelicPoints)) (μ : Measure σ.FiniteAdelicPoints)
    [μ.IsMulLeftInvariant] (hμ : μ (K : Set σ.FiniteAdelicPoints) = 1)
    (χ : Subgroup.center (σ.Points ℝ) →* ℂˣ) (a : LevelHeckeAlgebra ℂ K)
    (π : Representation ℂ σ.FiniteAdelicPoints U)
    (j : U →ₗ[ℂ] W) (v : Langlands.fixedVectors π K) :
    ∫ g, finiteWeightedTest σ χ (toComplexFunction a) g •
        j (twist (finiteScaleTwistCharacter σ χ) π g v) ∂μ =
      j ((a • v : Langlands.fixedVectors π K) : U) := by
  refine Eq.trans (integral_congr_ae (Filter.Eventually.of_forall fun g => ?_))
    (integral_toComplexFunction_smul_apply hK μ hμ a π j v)
  change finiteWeightedTest σ χ (toComplexFunction a) g •
      j (twist (finiteScaleTwistCharacter σ χ) π g v) =
    toComplexFunction a g • j (π g v)
  rw [← j.map_smul, finiteWeightedTest_smul_finiteTwistAction, j.map_smul]

end Langlands.Shimura.KottwitzGlobal
