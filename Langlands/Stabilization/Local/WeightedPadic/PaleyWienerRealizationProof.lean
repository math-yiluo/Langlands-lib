import Langlands.Stabilization.Local.WeightedPadic.PaleyWienerRealization
import Langlands.Stabilization.Local.WeightedPadic.ProjectedFourierProof
import Langlands.Stabilization.Local.HeightCutoffProof

/-! # Realizing a finite height localization at uniform level -/

noncomputable section
open Classical MeasureTheory

namespace Langlands.Stabilization.Local.WeightedPadic
open HarmonicAnalysis HarishChandraSchwartz Spectral

universe u v w t r s k l

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (σ : Measure (RealTorus Λ)) [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ]

/-- Extract a coefficient of a finite expansion, also at heights outside the support. -/
private theorem coefficient_expansion (hΛ : FullLattice Λ) {c : Λ → ℂ}
    (hc : (Function.support c).Finite) (X : Λ) :
    heightCoefficient σ (fun μ => ∑ᶠ Y, c Y * phase Y μ) X = c X := by
  have : CompactSpace (RealTorus Λ) := hΛ.compact
  let S := insert X hc.toFinset
  have hX : X ∈ S := Finset.mem_insert_self _ _
  have expand (μ : RealTorus Λ) : (∑ᶠ Y, c Y * phase Y μ) = ∑ Y ∈ S, phase Y μ * c Y := by
    rw [finsum_eq_sum_of_support_subset _ (s := S) (fun Y hY =>
      Finset.mem_insert_of_mem (hc.mem_toFinset.mpr
        (Function.support_mul_subset_left c (fun Z => phase Z μ) hY)))]
    exact Finset.sum_congr rfl fun Y _ => mul_comm _ _
  simp_rw [heightCoefficient, expand, Finset.mul_sum, ← mul_assoc, phase_sub_height]
  rw [integral_finsetSum _ (fun Y _ =>
    ((phase_continuous (Y - X)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).mul_const (c Y))]
  simp_rw [integral_mul_const, integral_phase hΛ σ, sub_eq_zero]
  simp [hX]

variable {M : Type u} [Group M] [TopologicalSpace M] {D : HeightChart M Λ}
    {ι : Type w} {O : OrbitalChart D ι} {G : Type t} [Group G] [TopologicalSpace G]
    {I : Type s} {T : Type r} {V : Type k} [AddCommGroup V] [Module ℂ V]
    (P : TemperedModel.{u,v,w,t,r,s,k,l} O G I T V)

namespace TemperedModel

private theorem spectrum_separates (hr : P.Regular) (hpw : P.PaleyWiener) :
    P.spectrum.TraceSeparates := by
  refine ⟨fun i => hr.1 (P.rep i), ?_⟩
  intro q hq
  apply hpw.1 q
  have hker : Submodule.span ℂ (Set.range fun z : I × RealTorus Λ => P.twist z.2 (P.rep z.1)) ≤
      LinearMap.ker (P.tr.flip q) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, μ⟩, rfl⟩
    exact LinearMap.mem_ker.mpr (hq i μ)
  rw [P.span] at hker
  exact fun x => hker (show x ∈ (⊤ : Submodule ℂ V) from Submodule.mem_top)

omit [IsProbabilityMeasure σ] in
/-- For each height, integrate the linear twisted evaluations before taking the finite sum. -/
private theorem localized_linear (hΛ : FullLattice Λ) (hr : P.Regular)
    (f : SchwartzBruhat G) (b : Λ → ℂ) (hb : (Function.support b).Finite) :
    ∃ a : V →ₗ[ℂ] ℂ, ∀ x, a x = P.localized σ f b x := by
  have : CompactSpace (RealTorus Λ) := hΛ.compact
  have hint (X : Λ) (x : V) : Integrable (fun μ => phase (-X) μ * P.J (P.twist μ x) f) σ :=
    ((phase_continuous (-X)).mul (hr.2 x f)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let L (X : Λ) : V →ₗ[ℂ] ℂ :=
    { toFun := fun x => heightCoefficient σ (fun μ => P.J (P.twist μ x) f) X
      map_add' := by
        intro x y
        simp only [heightCoefficient, map_add, LinearMap.add_apply, mul_add]
        exact integral_add (hint X x) (hint X y)
      map_smul' := by
        intro a x
        simp only [heightCoefficient, map_smul, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, mul_left_comm _ a, integral_const_mul] }
  refine ⟨∑ X ∈ hb.toFinset, b X • L X, fun x => ?_⟩
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, localized]
  exact (finsum_eq_sum_of_support_subset _ (s := hb.toFinset) fun X hX =>
    hb.mem_toFinset.mpr (Function.support_mul_subset_left b (fun Y => L Y x) hX)).symm

omit [IsProbabilityMeasure σ] in
/-- Translating the negative-phase integral contributes a positive phase. -/
private theorem localized_twist (f : SchwartzBruhat G) (b : Λ → ℂ) (x : V) (ν : RealTorus Λ) :
    P.localized σ f b (P.twist ν x) =
      ∑ᶠ X, b X * heightCoefficient σ (fun μ => P.J (P.twist μ x) f) X * phase X ν := by
  refine finsum_congr fun X => ?_
  rw [mul_assoc, heightCoefficient, heightCoefficient,
    ← integral_add_left_eq_self (μ := σ) (fun μ => phase (-X) μ * P.J (P.twist μ x) f) ν,
    ← integral_mul_const]
  have cancel : phase (-X) ν * phase X ν = 1 := by
    rw [phase_sub_height, sub_self]
    simp [phase]
  congr 1
  apply integral_congr_ae
  filter_upwards with μ
  rw [P.add, add_comm ν μ, phase_add, mul_right_comm _ (P.J _ f),
    mul_assoc (phase (-X) μ), cancel, mul_one]

private theorem localized_polynomial
    (hΛ : FullLattice Λ) (f : SchwartzBruhat G) (b : Λ → ℂ) (hb : (Function.support b).Finite)
    (j : T) (S : (P.orbit j).DescentSeries (fun x => P.J x f)) :
    (P.orbit j).Polynomial (P.localized σ f b) := by
  let F := P.orbit j
  let _ := S.groups
  obtain ⟨hfin, heq⟩ := projectedFourier σ F.q F.pull S.other S.d S.c S.window
    (fun ν => P.J (F.induce ν) f) b hΛ F.full F.dual S.summable S.expansion
    S.support S.transverse hb
  refine ⟨_, hfin, fun ν => ?_⟩
  simp_rw [localized, P.commute]
  exact heq ν

omit [σ.IsAddHaarMeasure] [IsProbabilityMeasure σ] in
private theorem localized_zero (f : SchwartzBruhat G) (b : Λ → ℂ) (x : V)
    (hx : ∀ μ, P.J (P.twist μ x) f = 0) : P.localized σ f b x = 0 := by
  simp [localized, heightCoefficient, hx]

/-- The trace identity on all virtual classes gives every localized coefficient
for the same compact representative. -/
private theorem realized_coefficients (hΛ : FullLattice Λ) (f : SchwartzBruhat G)
    (b : Λ → ℂ) (hb : (Function.support b).Finite) (q : O.compact.Q)
    (hq : ∀ x, P.tr x q = P.localized σ f b x) (i : I) (X : Λ) :
    P.spectrum.traceCoefficient σ i X q = P.spectrum.weightedCoefficient σ i X f * b X := by
  let c (Y : Λ) := b Y * P.spectrum.weightedCoefficient σ i Y f
  have hc : (Function.support c).Finite :=
    hb.subset (Function.support_mul_subset_left b (fun Y => P.spectrum.weightedCoefficient σ i Y f))
  have he (μ : RealTorus Λ) : P.spectrum.trace i μ q = ∑ᶠ Y, c Y * phase Y μ :=
    (hq (P.twist μ (P.rep i))).trans (P.localized_twist σ f b (P.rep i) μ)
  simp_rw [WeightedSpectrum.traceCoefficient, he]
  exact (coefficient_expansion σ hΛ hc X).trans (mul_comm _ _)

end TemperedModel

/-- The Paley–Wiener step in Waldspurger §6.4 (7)–(9) for a p-adic tempered model. -/
theorem paleyWienerRealization :
    PaleyWienerRealizationStatement.{u,v,w,t,r,s,k,l} := by
  intro M _ _ _ _ _ _ E _ _ Λ D ι O G _ _ _ _ _ _ I T V _ _ P σ _ _ hΛ hr hlev hpw hdes
  have poly (f : SchwartzBruhat G) (b : Λ → ℂ) (hb : (Function.support b).Finite) (j : T) :
      (P.orbit j).Polynomial (P.localized σ f b) := by
    obtain ⟨S⟩ := hdes j f
    exact P.localized_polynomial σ hΛ f b hb j S
  refine ⟨P.spectrum_separates hr hpw, fun i => hr.2 (P.rep i),
    fun f b hb => ⟨P.localized_linear σ hΛ hr f b hb, poly f b hb, P.localized_twist σ f b⟩, ?_⟩
  have realize (K : CompactOpenSubgroup G) : ∃ U : CompactOpenSubgroup M,
      ∀ f : SchwartzBruhat G, IsBiInvariant K.toSubgroup f →
      ∀ b : Λ → ℂ, (Function.support b).Finite →
        ∃ φ : SchwartzBruhat M, IsBiInvariant U.toSubgroup φ ∧
          ∀ x, P.tr x (O.compact.classOf φ) = P.localized σ f b x := by
    obtain ⟨H, A, hHA⟩ := hlev K
    obtain ⟨U, hU⟩ := hpw.2 H
    refine ⟨U, ?_⟩
    intro f hf b hb
    obtain ⟨hH, hA⟩ := hHA f hf
    obtain ⟨a, ha⟩ := P.localized_linear σ hΛ hr f b hb
    rw [← funext ha]
    apply hU a
    · intro x hx
      exact (ha x).trans (P.localized_zero σ f b x (hH x hx))
    · refine ⟨A, fun j hj ν => (ha _).trans (P.localized_zero σ f b _ ?_)⟩
      intro μ
      rw [P.commute]
      exact hA j hj _
    · rw [funext ha]
      exact poly f b hb
  refine ⟨realize, fun K => ?_⟩
  obtain ⟨U, hU⟩ := realize K
  refine ⟨U, ?_⟩
  intro f hf b hb
  obtain ⟨φ, hφ, he⟩ := hU f hf b hb
  exact ⟨φ, hφ, P.realized_coefficients σ hΛ f b hb _ he⟩

end Langlands.Stabilization.Local.WeightedPadic
