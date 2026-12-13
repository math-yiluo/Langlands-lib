import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.CentralRegularSubspace
import Langlands.Representation.RealReductive.HarishChandraModuleExistsProof
import Langlands.Representation.RealReductive.RegularL2DirectionalDerivative

/-! # Harish-Chandra maps from smooth regular coefficients -/

noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set Langlands.Analysis Langlands.Archimedean
open scoped Topology

universe u v w

namespace Langlands.RealReductive.RealReductiveGroup

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [R1Space G]
  (R : RealReductiveGroup 𝔸 G)

local instance regularHCNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance regularHCNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance regularHCExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

local notation "S" => R.smoothScalarFunctions
local notation "K" => R.maximalCompact
local notation "tr" => R.smoothScalarBiTranslate

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] [SigmaFinite μ]
  [μ.IsMulRightInvariant] [μ.InnerRegularCompactLTTop] [IsLocallyFiniteMeasure μ]

/-- A nonzero linear map into the smooth regular model with compact and pointwise
right Lie covariance gives an equivariant map into its Harish-Chandra space,
provided the regular model is admissible. -/
def CentralRegularHarishChandraMapStatement
    (A : Ideal R.envelopingCenter) {n : ℕ} (k : Fin n → K) (c : K → Fin n → ℂ) : Prop :=
  have := ‹μ.IsHaarMeasure›;
  have := ‹SigmaFinite μ›;
  ∀ (hR : R.IsInnerType),
    let σ := R.centralRegularRepresentation μ A k c hR
    let J : σ.Space →ₗᵢ[ℂ] Lp ℂ 2 μ := (R.centralRegularSubspace μ A k c).subtypeₗᵢ
    IsAdmissibleLC σ.action K →
    ∀ {V : Type w} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ K V)
      (D : R.lieAlgebra → V → V) (L : V →ₗ[ℂ] R.centralRegularSmoothSpace μ A k c),
      L ≠ 0 →
      (∀ y : V, FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun a : K => ρ a y))) →
      (∀ a y, (L (ρ a y) : S) = tr 1 (a : G) (L y : S)) →
      (∀ X y g, HasDerivAt (fun t : ℝ => ((L y : S) : G → ℂ) (g * R.exp (t • X)))
        (((L (D X y) : S) : G → ℂ) g) 0) →
      ∃ U : V →ₗ[ℂ] harishChandraSpace R σ.toFrechet, U ≠ 0 ∧
        (∀ y, J (U y).val = R.centralRegularSmoothToLp μ A k c (L y)) ∧
        (∀ a y, U (ρ a y) = harishChandraKAction R σ.toFrechet a (U y)) ∧
        ∀ X y, U (D X y) = harishChandraLieOperator R σ.toFrechet X (U y)

set_option maxHeartbeats 1500000 in
theorem centralRegularHarishChandraMap
    (A : Ideal R.envelopingCenter) {n : ℕ} (k : Fin n → K) (c : K → Fin n → ℂ) :
    CentralRegularHarishChandraMapStatement.{u, v, w} R μ A k c := by
  intro hR σ J hadm V _ _ ρ D L hL hfinite hK hD
  let W := R.centralRegularSubspace μ A k c
  let A₀ := R.centralRegularSmoothToLp μ A k c
  let B₀ : V →ₗ[ℂ] W := (A₀.comp L).codRestrict W fun y =>
    Submodule.le_topologicalClosure _ ⟨L y, rfl⟩
  let B : V →ₗ[ℂ] σ.Space := B₀
  have hB (y : V) : J (B y) = A₀ (L y) := rfl
  have hny : B ≠ 0 := by
    intro hz
    apply hL
    ext y : 1
    have hF := congrArg (fun E : V →ₗ[ℂ] σ.Space => J (E y)) hz
    have h0 : A₀ (L y) = 0 := by simpa only [hB, LinearMap.zero_apply, map_zero] using hF
    have hLp := ((R.mem_centralRegularSmoothSpace μ A k c (L y : S)).mp (L y).property).1
    change hLp.toLp ((L y : S) : G → ℂ) = 0 at h0
    have hae := hLp.coeFn_toLp
    rw [h0] at hae
    have hae' := Lp.coeFn_zero ℂ 2 μ
    have he := Measure.eq_of_ae_eq (hae.symm.trans hae')
      (L y : S).property.continuous continuous_const
    exact Subtype.ext (Subtype.ext he)
  have hBK (a : K) (y : V) : B (ρ a y) = σ.action (a : G) (B y) := by
    apply J.injective
    change A₀ (L (ρ a y)) = compactRightRegular μ (a : G) (A₀ (L y))
    have hLp := ((R.mem_centralRegularSmoothSpace μ A k c (L y : S)).mp (L y).property).1
    have hLp' := ((R.mem_centralRegularSmoothSpace μ A k c (L (ρ a y) : S)).mp
      (L (ρ a y)).property).1
    obtain ⟨hp, ht⟩ := R.toLp_smoothScalarRightTranslate μ (L y : S) hLp (a : G)
    change hLp'.toLp _ = compactRightRegular μ (a : G) (hLp.toLp _)
    rw [← ht]
    have he := hK a y
    apply Lp.ext
    refine (MemLp.coeFn_toLp _).trans ((EventuallyEq.of_eq ?_).trans (hp.coeFn_toLp.symm))
    exact congrArg (fun q : S => (q : G → ℂ)) he
  have hfiniteB (y : V) :
      B y ∈ kFiniteVectors σ.toFrechet.linearRepresentation K := by
    let orbit (a : K) : W := σ.action (a : G) (B y)
    let Orb := Submodule.span ℂ (Set.range orbit)
    change FiniteDimensional ℂ Orb
    let Y := Submodule.span ℂ (Set.range fun a : K => ρ a y)
    let : FiniteDimensional ℂ Y := hfinite y
    let B' : Y →ₗ[ℂ] W := B₀.comp Y.subtype
    let Y' := B'.range
    let : FiniteDimensional ℂ Y' := LinearMap.finiteDimensional_range B'
    have hle : Orb ≤ Y' := by
      apply Submodule.span_le.mpr
      rintro _ ⟨a, rfl⟩
      exact ⟨⟨ρ a y, Submodule.subset_span ⟨a, rfl⟩⟩, hBK a y⟩
    let incl : Orb →ₗ[ℂ] Y' := Submodule.inclusion hle
    exact FiniteDimensional.of_injective (V₂ := ↥Y') incl (Submodule.inclusion_injective hle)
  let U := B.codRestrict (harishChandraSpace R σ.toFrechet) (fun y =>
    harishChandraSpace_eq_kFiniteVectors R σ.toFrechet hadm ▸ hfiniteB y)
  refine ⟨U, ?_, fun _ => rfl, fun a y => Subtype.ext (hBK a y), ?_⟩
  · intro h
    apply hny
    ext y : 1
    exact congrArg (fun E : V →ₗ[ℂ] harishChandraSpace R σ.toFrechet => (E y).val) h
  · intro X y
    have hf := ((R.mem_centralRegularSmoothSpace μ A k c (L y : S)).mp (L y).property).1
    have hq := ((R.mem_centralRegularSmoothSpace μ A k c (L (D X y) : S)).mp (L (D X y)).property).1
    let q : C(G, ℂ) := ⟨_, (L (D X y) : S).property.continuous⟩
    have h := (R.regularL2DirectionalDerivative μ X ((L y : S) : G → ℂ) q hf hq
      (hD X y)).tendsto_slope_zero
    have hfb : HasLieDerivativeFrechet R σ.toFrechet X (B y) (B (D X y)) := by
      change Tendsto (fun t : ℝ => t⁻¹ • (σ.action (R.exp (t • X)) (B y) - B y))
        (𝓝[≠] (0 : ℝ)) (𝓝 (B (D X y)))
      apply (J.isometry.isEmbedding.tendsto_nhds_iff).mpr
      have hzero : compactRightRegular μ (R.exp ((0 : ℝ) • X)) (hf.toLp _) = hf.toLp _ := by
        rw [zero_smul, R.exp_zero, map_one, Module.End.one_apply]
      have hJ (t : ℝ) : J (t⁻¹ • (σ.action (R.exp (t • X)) (B y) - B y)) =
          t⁻¹ • (compactRightRegular μ (R.exp (t • X)) (hf.toLp _) - hf.toLp _) := rfl
      change Tendsto (fun t : ℝ => J (t⁻¹ • (σ.action (R.exp (t • X)) (B y) - B y)))
        (𝓝[≠] (0 : ℝ)) (𝓝 (hq.toLp q))
      simp only [hJ]
      simpa only [zero_add, hzero] using h
    exact Subtype.ext hfb.lieDerivativeFrechet_eq.symm

end Langlands.RealReductive.RealReductiveGroup
