import Langlands.Covering.KazhdanPatterson.KPWhittakerIntegralConvergence
import Langlands.Covering.KazhdanPatterson.KPWhittakerTestVector

/-! # The Jacquet integrals of Kazhdan and Patterson -/

noncomputable section

open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape permutation)
open GeneralLinear.BlockShape (singletons)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe u

section Spanning

/-- A family `ℓ` of linear forms indexed by a group `G`, lying in a space `W` of dimension the
index of a finite index subgroup `Ω`, spans `W` once it separates the cosets of `Ω`: for each `η`
some vector `f` has `ℓ η' f ≠ 0` exactly when `η'⁻¹ η ∈ Ω`. The forms at representatives of the
cosets are then linearly independent, and there are as many of them as the dimension of `W`. -/
theorem span_range_eq_of_separating {G : Type*} [Group G] (Ω : Subgroup G) [Ω.FiniteIndex]
    {V : Type*} [AddCommGroup V] [Module ℂ V] (W : Submodule ℂ (Module.Dual ℂ V))
    (hW : Module.rank ℂ W = Ω.index) (ℓ : G → Module.Dual ℂ V) (hℓ : ∀ η, ℓ η ∈ W)
    (hsep : ∀ η, ∃ f : V, ∀ η', ℓ η' f ≠ 0 ↔ η'⁻¹ * η ∈ Ω) :
    Submodule.span ℂ (Set.range ℓ) = W := by
  classical
  let : Fintype (G ⧸ Ω) := Fintype.ofFinite _
  let b : G ⧸ Ω → Module.Dual ℂ V := fun q => ℓ q.out
  have hli : LinearIndependent ℂ b := by
    rw [linearIndependent_iff']
    intro s c hs q hq
    obtain ⟨f, hf⟩ := hsep q.out
    have h1 : ∑ i ∈ s, c i * b i f = 0 := by
      have h2 := congrArg (fun φ : Module.Dual ℂ V => φ f) hs
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] using h2
    rw [Finset.sum_eq_single q] at h1
    · exact (mul_eq_zero.mp h1).resolve_right ((hf q.out).mpr (by simp))
    · intro q' _ hq'
      have h0 : b q' f = 0 := by
        by_contra hne
        apply hq'
        exact (QuotientGroup.out_eq' q').symm.trans
          ((QuotientGroup.eq.mpr ((hf q'.out).mp hne)).trans (QuotientGroup.out_eq' q))
      rw [h0, mul_zero]
    · intro h
      exact absurd hq h
  have : FiniteDimensional ℂ W := FiniteDimensional.of_rank_eq_nat hW
  have hle : Submodule.span ℂ (Set.range b) ≤ W :=
    Submodule.span_le.mpr (by rintro _ ⟨q, rfl⟩; exact hℓ _)
  have heq : Submodule.span ℂ (Set.range b) = W := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [finrank_span_eq_card hli, Module.finrank_eq_of_rank_eq hW, Subgroup.index_eq_card,
      Nat.card_eq_fintype_card]
  refine le_antisymm (Submodule.span_le.mpr (by rintro _ ⟨η, rfl⟩; exact hℓ η)) ?_
  rw [← heq]
  exact Submodule.span_mono (by rintro _ ⟨q, rfl⟩; exact ⟨q.out, rfl⟩)

end Spanning

section Cover

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m n : ℕ} {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {ε : FaithfulCoefficientCharacter (rootsOfUnity n F)}
  (hn : (n : F) ≠ 0)

/-- The Jacquet integral `f ↦ ∫ conj (θ u) f (η g⁻¹ u) du` as a linear form, for an `η` at which
the integrand is integrable for every `f`. -/
def kpWhittakerIntegralForm (P : KPPrincipalSeriesCharacter σ D ε)
    (ψ : UnitaryAdditiveCharacter F) (η g : σ.Extension)
    (μ : @Measure (kpWhittakerSubgroup σ D hn) (kpWhittakerBorel σ D hn))
    (hint : letI := D.topology; letI := kpWhittakerBorel σ D hn;
      ∀ f : (P.principalSeries hn).obj, Integrable (kpWhittakerIntegrand hn P ψ η g f) μ) :
    letI := D.topology; Module.Dual ℂ (P.principalSeries hn).obj :=
  letI := D.topology
  letI := kpWhittakerBorel σ D hn
  { toFun := fun f => ∫ u, kpWhittakerIntegrand hn P ψ η g f u ∂μ
    map_add' := fun f f' => by
      have hpt : kpWhittakerIntegrand hn P ψ η g (f + f') =
          fun u => kpWhittakerIntegrand hn P ψ η g f u + kpWhittakerIntegrand hn P ψ η g f' u :=
        funext fun u => mul_add _ _ _
      rw [hpt, integral_add (hint f) (hint f')]
    map_smul' := fun a f => by
      have hpt : kpWhittakerIntegrand hn P ψ η g (a • f) =
          fun u => a * kpWhittakerIntegrand hn P ψ η g f u :=
        funext fun u => mul_left_comm _ _ _
      rw [hpt, integral_const_mul]
      rfl }

theorem kpWhittakerIntegralForm_apply (P : KPPrincipalSeriesCharacter σ D ε)
    (ψ : UnitaryAdditiveCharacter F) (η g : σ.Extension)
    (μ : @Measure (kpWhittakerSubgroup σ D hn) (kpWhittakerBorel σ D hn))
    (hint : letI := D.topology; letI := kpWhittakerBorel σ D hn;
      ∀ f : (P.principalSeries hn).obj, Integrable (kpWhittakerIntegrand hn P ψ η g f) μ)
    (f : letI := D.topology; (P.principalSeries hn).obj) :
    kpWhittakerIntegralForm hn P ψ η g μ hint f =
      (letI := kpWhittakerBorel σ D hn; ∫ u, kpWhittakerIntegrand hn P ψ η g f u ∂μ) :=
  rfl

end Cover

/-- The Jacquet integrals at a fixed cover with the parameter `c` torus formula: convergence
comes from the convergence of the long intertwining integral, the Whittaker property and the
translation rule from the invariance of the Haar measure and the covariance of scalar values, the
separation from the test vectors of Lemma I.3.1, and the spanning from the separation and the
dimension of the space of Whittaker functionals. -/
theorem kpWhittakerIntegralAtCover {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ,
      σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) :
    KPWhittakerIntegralAtCover σ H c hn hA hσ := by
  intro D ε P π hπ hroot g hg μ hμ ψ
  let : TopologicalSpace σ.Extension := D.topology
  let : MeasurableSpace (kpWhittakerSubgroup σ D hn) := kpWhittakerBorel σ D hn
  have hconv : letI := kpIntertwiningBorel σ D hn g;
      ∀ (μ' : Measure (kpIntertwiningSubgroup σ D hn g)), μ'.IsHaarMeasure →
        ∀ (f : (P.principalSeries hn).obj) (x : σ.Extension),
          Integrable (fun a : kpIntertwiningSubgroup σ D hn g =>
            P.scalarValue hn f (g⁻¹ * a.val * x)) μ' := by
    intro μ' hμ' f x
    obtain ⟨I, HI⟩ := kpIntertwiningConvergenceAtCover σ H c hn hA hσ D ε P Fin.revPerm g hg π
      hπ (fun i j h _ => hroot i j h) μ' hμ'
    exact (HI f x).1
  have hint : ∀ (η : leviPreimage (singletons (r + 1)) σ) (f : (P.principalSeries hn).obj),
      Integrable (kpWhittakerIntegrand hn P ψ η.val g f) μ :=
    fun η f => integrable_kpWhittakerIntegrand hn P ψ hg hconv μ hμ η f
  let ℓ : leviPreimage (singletons (r + 1)) σ → Module.Dual ℂ (P.principalSeries hn).obj :=
    fun η => kpWhittakerIntegralForm hn P ψ η.val g μ (hint η)
  have hW : ∀ η, ℓ η ∈ kpWhittakerFunctionals σ D hn ψ (P.principalSeries hn).obj.representation :=
    fun η y f => integral_kpWhittakerIntegrand_action hn P ψ η.val g μ hμ y f
  have hsep : ∀ η, ∃ f : (P.principalSeries hn).obj, ∀ η', ℓ η' f ≠ 0 ↔ η'⁻¹ * η ∈ P.subgroup :=
    fun η => exists_kpWhittakerTestVector hn P ψ hg μ hμ η
  refine ⟨ℓ, fun η f => ⟨hint η f, rfl⟩, hW, ?_, hsep, ?_⟩
  · intro h η
    refine LinearMap.ext fun f => ?_
    change ∫ u, kpWhittakerIntegrand hn P ψ (h.val * η).val g f u ∂μ =
      kpWhittakerShiftFactor hn P h * ∫ u, kpWhittakerIntegrand hn P ψ η.val g f u ∂μ
    simp_rw [kpWhittakerIntegrand_shift hn P ψ g h η f]
    exact integral_const_mul _ _
  · obtain ⟨hfin, hrank⟩ := kpWhittakerDimension F r n σ D hn ε ψ P.subgroup P.maximal
      P.character P.continuous_character P.coefficient
    exact span_range_eq_of_separating P.subgroup _ hrank ℓ hW hsep

/-- Kazhdan–Patterson, §I.3, pp. 74–75: the Jacquet integrals on the genuine principal series of
the parameter `c` covers of `GL_{r+1}` converge absolutely, are Whittaker functionals, satisfy the
translation rule, are separated by the vectors of Lemma I.3.1 and span the space of Whittaker
functionals. -/
theorem kpWhittakerIntegral : KPWhittakerIntegralStatement.{u} := by
  intro F _ _ _ _ r n _ hζ hn H _ c hc ψ _ hA σ hσ
  exact kpWhittakerIntegralAtCover σ H c hn hA hσ

end Langlands.KazhdanPatterson
