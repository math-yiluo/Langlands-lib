import Langlands.Endoscopy.Weighted.UnitEvaluation
import Langlands.Endoscopy.TwistedSpaceChart

/-! # The regular weighted integral in two Haar frames: proof

The three parts of `UnitEvaluationStatement`: the hyperspecial unit test, uniqueness of the
three measures of a `UnitQuotientMeasures` frame, and agreement of the two unit evaluations on
the span of regular presentations. See `UnitEvaluationProof.md`.
-/

noncomputable section

open MeasureTheory Langlands.Endoscopy.SimultaneousTransfer Langlands.QuotientIntegration
open scoped ENNReal NNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t l

section Haar

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- Two Haar measures with the same value on one compact open subgroup are equal. -/
private theorem haar_eq_of_subgroup (μ μ' : Measure G) [μ.IsHaarMeasure] [μ'.IsHaarMeasure]
    (K : Subgroup G) (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    (h : μ' (K : Set G) = μ (K : Set G)) : μ' = μ := by
  have hpos : μ (K : Set G) ≠ 0 := hKo.measure_ne_zero μ ⟨1, K.one_mem⟩
  have hfin : μ (K : Set G) ≠ ⊤ := hKc.measure_lt_top.ne
  have hsm := Measure.isMulLeftInvariant_eq_smul μ' μ
  have hB : μ' (K : Set G) = (Measure.haarScalarFactor μ' μ : ℝ≥0∞) * μ (K : Set G) := by
    conv_lhs => rw [hsm]
    rfl
  rw [h, eq_comm, ENNReal.mul_eq_right hpos hfin] at hB
  have hc : Measure.haarScalarFactor μ' μ = 1 := by exact_mod_cast hB
  rw [hsm, hc, one_smul]

end Haar

section Test

variable {A : Tests.{u,v}} (R : Ordinary A) [TopologicalSpace R.X]

/-- The chosen coset is the image of `K` under the chart homeomorphism at the chosen point;
it is compact and open, and closed because an open subgroup is closed. -/
private theorem coset_isClopen_isCompact (hR : R.space.IsTopological) :
    IsClopen R.coset ∧ IsCompact R.coset := by
  let e := R.space.chartHomeomorph hR R.point
  have he : R.coset = e '' (R.measure.K : Set R.G) := rfl
  have hKc : IsClosed (R.measure.K : Set R.G) :=
    Subgroup.isClosed_of_isOpen R.measure.K R.measure.isOpen
  rw [he]
  exact ⟨⟨e.isClosed_image.2 hKc, e.isOpen_image.2 R.measure.isOpen⟩,
    R.measure.isCompact.image e.continuous⟩

omit [TopologicalSpace R.X] in
/-- For an origin `k₀ δ` with `k₀ ∈ K`, the twisted coset `K (k₀ δ)` is the chosen coset `K δ`. -/
private theorem image_left_eq_coset {p : R.X} (hp : p ∈ R.coset) :
    (fun k => R.space.left k p) '' (R.measure.K : Set R.G) = R.coset := by
  obtain ⟨k₀, hk₀, rfl⟩ := hp
  ext x
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k * k₀, R.measure.K.mul_mem hk hk₀, R.space.mul_left k k₀ R.point⟩
  · rintro ⟨k, hk, rfl⟩
    refine ⟨k * k₀⁻¹, R.measure.K.mul_mem hk (R.measure.K.inv_mem hk₀), ?_⟩
    change R.space.left (k * k₀⁻¹) (R.space.left k₀ R.point) = R.space.left k R.point
    rw [← R.space.mul_left, inv_mul_cancel_right]

/-- The unit with subgroup `K` and origin the chosen point. Its normalization is
`δ k = ad(δ)(k) δ` together with `ad(δ)(K) = K`. -/
private def pointUnit : TwistedUnit R.space where
  K := R.measure.K
  isOpen := R.measure.isOpen
  isCompact := R.measure.isCompact
  origin := R.point
  normalizes := by
    have hK : (R.space.ad R.point) '' (R.measure.K : Set R.G) = R.measure.K := by
      have h := congrArg (fun S : Subgroup R.G => (S : Set R.G)) R.normalizes
      simpa only [Subgroup.coe_map, MulEquiv.coe_toMonoidHom] using h
    have hr : R.space.right R.point = fun k => R.space.left (R.space.ad R.point k) R.point :=
      funext (R.space.right_eq_left_ad R.point)
    rw [hr, ← Set.image_image (fun k => R.space.left k R.point) (R.space.ad R.point), hK]

end Test

/-- The hyperspecial unit test is the indicator of the chosen coset; it is locally constant and
compactly supported. -/
theorem unitTest : UnitTestStatement.{u,v} := by
  intro A R _ _ hR
  obtain ⟨hclopen, hcompact⟩ := coset_isClopen_isCompact R hR
  refine ⟨⟨pointUnit R, rfl, rfl⟩, fun U hUK hUo => ?_⟩
  have htest : U.test R.space = R.coset.indicator fun _ => 1 := by
    unfold TwistedUnit.test
    rw [hUK, image_left_eq_coset R hUo]
  rw [htest]
  refine ⟨rfl, ?_, ?_⟩
  · exact (LocallyConstant.indicator (LocallyConstant.const R.X (1 : ℂ)) hclopen).isLocallyConstant
  · exact HasCompactSupport.intro' hcompact hclopen.isClosed
      (fun x hx => Set.indicator_of_notMem hx _)

/-- Two `UnitQuotientMeasures` frames whose subgroup measures agree on one compact open
subgroup coincide. -/
theorem unitMeasures : UnitMeasuresStatement.{u} := by
  intro G X _ _ _ _ _ _ _ _ B U H _ _ _ _ dg dg' dh dh' _ _ ν ν' h₁ h₂ C hCo hCc hC
  have := h₁.ambient
  have := h₂.ambient
  have := h₁.centralizer
  have := h₂.centralizer
  have := h₁.closed.locallyCompactSpace
  have : SecondCountableTopology H :=
    TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have hg : dg = dg' :=
    haar_eq_of_subgroup dg' dg U.K U.isOpen U.isCompact (by rw [h₁.mass, h₂.mass])
  have hh : dh = dh' := (haar_eq_of_subgroup dh dh' C hCo hCc hC.symm).symm
  subst hg hh
  refine ⟨rfl, rfl, ?_⟩
  obtain ⟨ρ, -, hρ, -⟩ := exists_continuous_isNormalizingFunction H h₁.closed dh
  rw [h₁.compatible.eq_map_withDensity h₁.closed hρ,
    h₂.compatible.eq_map_withDensity h₁.closed hρ]

/-- A regular presentation of `(γ, z)` gives `R.r γ = z`. -/
private theorem r_eq_of_isUnitEvaluation (F : Type t) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {A : Tests.{u,v}} (R : Ordinary A)
    [T2Space R.G] [LocallyCompactSpace R.G] [SecondCountableTopology R.G] [TopologicalSpace R.X]
    (hR : R.space.IsTopological) (γ : Module.Dual ℂ A.Q) (δ : R.X) (H : Subgroup R.G) (z : ℂ)
    (hev : IsUnitEvaluation.{u,v,w,t,l} F R γ δ H z) : R.r γ = z := by
  obtain ⟨U, hUK, hUo, L, _, _, _, σ, hH, _, _, _, _, dg, dh, dh', _, _, ν, ν', C, ω, hω,
    E, _, _, _, Φ, a, height, hv, hm₁, hm₂, hCo, hCc, hC, hJ, rfl⟩ := hev
  obtain ⟨htest, hlc, hcs⟩ := (unitTest.{u,v} A R hR).2 U hUK hUo
  obtain ⟨-, -, hν⟩ := unitMeasures.{u} R.G R.X R.space U H R.measure.μ dg dh dh' ν ν' hm₁ hm₂
    C hCo hCc hC
  subst hν
  change R.J R.measure.μ (R.coset.indicator fun _ => 1) γ = _
  rw [← htest, (hJ _ hlc hcs).2]
  rfl

/-- The unit evaluation agrees with the scalar on the complex span of the regular
presentations. -/
theorem unitSpan : UnitSpanStatement.{u,v,w,t,l} := by
  intro F _ _ _ _ A R _ _ _ _ hR γ z hspan
  have hle : Submodule.span ℂ {p : Module.Dual ℂ A.Q × ℂ |
      ∃ δ H, IsUnitEvaluation.{u,v,w,t,l} F R p.1 δ H p.2} ≤ LinearMap.graph R.r := by
    rw [Submodule.span_le]
    rintro ⟨γ', z'⟩ ⟨δ, H, hev⟩
    exact (LinearMap.mem_graph_iff _ _).2
      (r_eq_of_isUnitEvaluation F R hR γ' δ H z' hev).symm
  exact ((LinearMap.mem_graph_iff _ _).1 (hle hspan)).symm

/-- `UnitEvaluationStatement`: the unit test, the uniqueness of the measures and the agreement
of the two evaluations on the span. -/
theorem unitEvaluation : UnitEvaluationStatement.{u,v,w,t,l} :=
  ⟨unitTest, unitMeasures, unitSpan⟩

end Langlands.Endoscopy.Weighted.Unramified
