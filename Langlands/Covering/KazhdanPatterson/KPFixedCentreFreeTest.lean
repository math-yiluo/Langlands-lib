import Langlands.Covering.KazhdanPatterson.KPFixedCentreTraceTransfer
import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportProof
import Langlands.Covering.KazhdanPatterson.KPLiftPowerTest
import Langlands.Covering.KazhdanPatterson.KPRegularStarSupport

/-! # Reproducing covered traces by tests over regular powers -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open GeneralLinear JacquetLanglands KTheory BaseChange
open NormalizedTwoCocycle.Extension (projection projection_inl inl)
open Classification (HasScalarCharacter)
open HarmonicAnalysis MeasureTheory
open private functional_value from Langlands.Covering.KazhdanPatterson.KPFixedCentreTraceTransfer
attribute [local instance] trivialCoefficientAction

/-- The part of a cover over regular semisimple powers in the linear group. -/
def kpRegularPowerLocus {F : Type} [Field F] {r n : ℕ}
    (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) : Set σ.Extension :=
  {y | IsRegularSemisimple (projection σ y) ∧ ∃ x, projection σ y = x ^ n}

private theorem interpolate_density {X I : Type} [Fintype I] [TopologicalSpace X]
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] (Φ : I → Distribution X) (T : Set X) (θ : I → X → ℂ)
    (hv : ∀ i, LocallyIntegrable (θ i) μ ∧ ∀ f : SchwartzBruhat X, Φ i f = ∫ x, f x * θ i x ∂μ)
    (hp : ∀ᵐ x ∂μ, (∀ i, θ i x = 0) ∨ ∃ y ∈ interior T, ∃ d : ℂ, ∃ a : I → ℂ,
      (∀ i, HasLocalValue μ (Φ i) y (a i)) ∧ ∀ i, θ i x = d * a i)
    (f : SchwartzBruhat X) :
    ∃ g : SchwartzBruhat X, Function.support g ⊆ T ∧ ∀ i, Φ i g = Φ i f := by
  classical
  let E : Submodule ℂ (SchwartzBruhat X) :=
    { carrier := {g | Function.support g ⊆ T}
      zero_mem' := by simp
      add_mem' := by
        intro g g' hg hg' y hy
        by_contra ht
        have h1 : g y = 0 := Classical.byContradiction fun h0 => ht (hg h0)
        have h2 : g' y = 0 := Classical.byContradiction fun h0 => ht (hg' h0)
        exact hy (by change g y + g' y = 0; rw [h1, h2, add_zero])
      smul_mem' := by
        intro c g hg y hy
        apply hg
        intro he
        exact hy (by change c • g y = 0; rw [he, smul_zero]) }
  let B := LinearMap.pi Φ
  suffices B f ∈ E.map B by
    obtain ⟨g, hg, he⟩ := this
    exact ⟨g, hg, fun i => congrFun he i⟩
  by_contra hn
  obtain ⟨L, hLf, hL⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  apply hLf
  let w := fun x i => f x * θ i x
  have hw : Integrable w μ := by
    apply integrable_pi_iff.mpr
    intro i
    exact (hv i).1.integrable_smul_left_of_hasCompactSupport f.continuous f.hasCompactSupport
  have he : B f = ∫ x, w x ∂μ := by
    funext i
    exact ((hv i).2 f).trans ((ContinuousLinearMap.proj i : (I → ℂ) →L[ℂ] ℂ).integral_comp_comm hw)
  rw [he]
  change L.toContinuousLinearMap _ = 0
  rw [← ContinuousLinearMap.integral_comp_comm _ hw]
  apply integral_eq_zero_of_ae
  filter_upwards [hp] with x hx
  change L (w x) = 0
  rcases hx with hz | ⟨y, hy, d, a, ha, heq⟩
  · rw [show w x = 0 by ext i; simp [w, hz], map_zero]
  have hz0 : HasLocalValue μ (L.comp B) y 0 := by
    refine ⟨interior T, isOpen_interior, hy, ?_⟩
    intro g hg
    rw [zero_mul]
    have hmem : L (B g) ∈ (E.map B).map L :=
      ⟨B g, ⟨g, hg.trans interior_subset, rfl⟩, rfl⟩
    rwa [hL, Submodule.mem_bot] at hmem
  have ha0 : L a = 0 := (functional_value μ Φ ha L).unique hz0
  rw [show w x = (f x * d) • a by ext i; simp [w, heq, mul_assoc], map_smul, ha0, smul_zero]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]

set_option maxHeartbeats 2400000 in
/-- Any test can be replaced by one over regular powers on a finite family
of genuine irreducible representations with the same full central character. -/
theorem exists_kpFreePowerTest
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hr : 0 < r) (c : ℤ)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace (σ).Extension := borel _
    haveI : BorelSpace (σ).Extension := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (Ω : Subgroup.center σ.Extension →* ℂˣ) {I : Type} [Fintype I] {V : I → Type}
      [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
      (ρ : ∀ i, Representation ℂ σ.Extension (V i)) (ha : ∀ i, IsAdmissible (ρ i)),
      (∀ i, (ρ i).IsIrreducible) →
      (∀ i a v, ρ i (inl σ a) v = (ε.val a : ℂ) • v) →
      (∀ i, HasScalarCharacter (ρ i) (Subgroup.center σ.Extension).subtype Ω) →
    ∀ f : SchwartzBruhat σ.Extension,
    ∃ g : SchwartzBruhat σ.Extension, Function.support g ⊆ kpRegularPowerLocus σ ∧
      ∀ i, Character.distribution μ (ρ i) (ha i) g = Character.distribution μ (ρ i) (ha i) f := by
  intro κ σ D
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  intro μ _ ε Ω I _ V _ _ ρ ha hi hg hz f
  choose θ hv hval _ using fun i => kpCharacterLocalIntegrability F n hζ hn hA H hH r hr c hc ψ hψ
    D (V i) (ρ i) (ha i) (hi i)
  apply interpolate_density μ (fun i => Character.distribution μ (ρ i) (ha i)) _ θ (fun i => hv i μ) _ f
  filter_upwards [ae_regularSemisimple_projection σ D hn μ] with x hx
  by_cases hgood : IsGoodCoverElement (projection σ) x
  · obtain ⟨z, y, he, hy⟩ := kpGoodRegularSupport F n hζ hn hA H hH r hr c hc ψ hψ x hx hgood
    let s := kpTwistedStarMap hn κ H c y
    have hs : projection σ s = y ^ n := projection_kpTwistedStarMap hn κ H c y
    have hr' : IsRegularSemisimple (projection σ s) := hs.symm ▸ hy
    have hmem : s ∈ interior (kpRegularPowerLocus σ) := by
      rw [mem_interior_iff_mem_nhds, show s = kpTwistedStarMap hn κ H c y from rfl,
        ← kpRegularStarOpen hn κ H c D y hy, Filter.mem_map]
      apply Filter.mem_of_superset ((BaseChange.isOpen_regularSemisimple (F := F) r).preimage
        (continuous_id.pow n) |>.mem_nhds (show IsRegularSemisimple (y ^ n) from hy))
      intro t ht
      have hpt : projection σ (kpTwistedStarMap hn κ H c t) = t ^ n :=
        projection_kpTwistedStarMap hn κ H c t
      exact ⟨hpt.symm ▸ (show IsRegularSemisimple (t ^ n) from ht), t, hpt⟩
    have hk : x * (z.val * s)⁻¹ ∈ (projection σ).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, map_mul, hs, he, mul_inv_cancel]
    rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hk
    obtain ⟨a, ha'⟩ := hk
    have ha'' : inl σ a * (z.val * s) = x := by rw [ha', inv_mul_cancel_right]
    refine Or.inr ⟨s, hmem, (ε.val a : ℂ) * (Ω z : ℂ), fun i => θ i s,
      fun i => hval i s hr' μ, ?_⟩
    intro i
    have h := hasCharacterValue_mul_left_of_scalar (hval i s hr') (hz i z)
    have h' := hasCharacterValue_mul_left_of_scalar h (hg i a)
    rw [Subgroup.subtype_apply, ha'', ← mul_assoc] at h'
    exact (hval i x hx).unique h'
  · exact Or.inl fun i => hasCharacterValue_eq_zero_of_not_good ε (hg i) (hval i x hx) hgood

end Langlands.KazhdanPatterson
