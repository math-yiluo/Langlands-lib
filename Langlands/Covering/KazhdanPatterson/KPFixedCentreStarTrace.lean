import Langlands.Covering.KazhdanPatterson.KPCharacterLiftOfTrace
import Langlands.Covering.KazhdanPatterson.KPRegularStarDual

/-! # Transfer of traces on tests supported over regular powers -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open JacquetLanglands HarmonicAnalysis MeasureTheory
open NormalizedTwoCocycle.Extension (projection projection_inl inl)
open Hecke.TestFunction (leftTranslate leftTranslate_apply)
attribute [local instance] trivialCoefficientAction

/-- A local value translated by a scalar action on a distribution. -/
theorem kpLocalValue_mul_left_of_haar {E : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [MeasurableSpace E] [BorelSpace E] (ν : Measure E) [ν.IsHaarMeasure] (Φ : Distribution E)
    {g z : E} {a b : ℂ} (h : HasLocalValue ν Φ g b)
    (hz : ∀ f, Φ (leftTranslate z f) = a * Φ f) : HasLocalValue ν Φ (z * g) (a * b) := by
  obtain ⟨U, hU, hg, hv⟩ := h
  refine ⟨(fun x => z⁻¹ * x) ⁻¹' U, hU.preimage (continuous_const.mul continuous_id),
    by simpa using hg, ?_⟩
  intro f hf
  let k := leftTranslate z⁻¹ f
  have hk : Function.support (k : E → ℂ) ⊆ U := by
    intro x hx
    have hzx : z * x ∈ Function.support (f : E → ℂ) := by
      simpa only [Function.mem_support, k, leftTranslate_apply, inv_inv] using hx
    have hx' : z⁻¹ * (z * x) ∈ U := hf hzx
    simpa using hx'
  have ht : leftTranslate z k = f := by ext x; simp [k]
  have hd := hz k
  rw [ht, hv k hk] at hd
  simpa only [k, leftTranslate_apply, inv_inv, integral_mul_left_eq_self, mul_assoc] using hd

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {r n : ℕ} [Fintype (rootsOfUnity n F)]
    (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
local notation "G" => GeneralLinear r F
local notation "σ" => κ.pointwiseMul (determinantTwist H c)

private theorem weighted_translate {A E : Type} [Group A] [Fintype A] [Group E]
    (ι : A →* E) (χ : A →* ℂˣ) (z : A) (f : E → ℂ) (y : E) (d e : ℂ) :
    d * (∑ a : A, f ((ι z)⁻¹ * (ι a * y)) * (χ a : ℂ)) / e =
      (χ z : ℂ) * (d * (∑ a : A, f (ι a * y) * (χ a : ℂ)) / e) := by
  rw [← mul_div_assoc, mul_left_comm (χ z : ℂ)]
  apply congrArg (fun q : ℂ => d * q / e)
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft z⁻¹) _ _ ?_
  intro a
  simp only [Equiv.coe_mulLeft, map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    mul_assoc]
  rw [mul_left_comm (χ z : ℂ), mul_inv_cancel_left₀ (Units.ne_zero _)]

theorem kpStarPullbackLinear_inl (z : rootsOfUnity n F) (f : (σ).Extension → ℂ) :
    kpStarPullbackLinear hn κ H c ε (fun x => f ((inl σ z)⁻¹ * x)) =
      (ε.val z : ℂ) • kpStarPullbackLinear hn κ H c ε f := by
  funext x
  exact weighted_translate (inl σ) ε.val z f (kpTwistedStarMap hn κ H c x)
    (kpWeylDiscriminantFactor (x ^ n) : ℂ) (kpWeylDiscriminantFactor x : ℂ)

/-- A distribution on the cover agreeing with scalar-normalized pullback on
all tests whose pullbacks are Schwartz–Bruhat. -/
theorem exists_kpStarDistribution (D : LocalSplitData (projection σ)) :
    letI := D.topology
    letI := D.isTopologicalGroup
    ∀ (Θ : Distribution G) (C : ℂ), ∃ Φ : Distribution (σ).Extension,
      (∀ (ft : SchwartzBruhat (σ).Extension) (f : SchwartzBruhat G),
        (∀ x, f x = kpStarPullback hn κ H c ε ft x) → Φ ft = C * Θ f) ∧
      ∀ (z : rootsOfUnity n F) (ft : SchwartzBruhat (σ).Extension),
        Φ (leftTranslate (inl σ z) ft) = (ε.val z : ℂ) * Φ ft := by
  let := D.topology
  have := D.isTopologicalGroup
  intro Θ C
  obtain ⟨L, hL⟩ := LinearMap.exists_extend Θ
  let Φ := C • (L.comp ((kpStarPullbackLinear hn κ H c ε).comp
    (schwartzBruhatSubmodule (σ).Extension).subtype))
  refine ⟨Φ, ?_, ?_⟩
  · intro ft f hf
    have he : kpStarPullbackLinear hn κ H c ε ft = f.val := (funext hf).symm
    change C * L (kpStarPullbackLinear hn κ H c ε ft) = _
    rw [he, ← hL]
    rfl
  · intro z ft
    change C * L (kpStarPullbackLinear hn κ H c ε (fun x => ft ((inl σ z)⁻¹ * x))) =
      (ε.val z : ℂ) * (C * L (kpStarPullbackLinear hn κ H c ε ft))
    rw [kpStarPullbackLinear_inl, map_smul, smul_eq_mul, mul_left_comm]

set_option maxHeartbeats 1600000 in
/-- A character lift gives the normalized trace identity on star pullbacks of
all tests supported over actual regular powers. The ordinary Haar measure is
chosen once for all representations and all tests. -/
theorem kpTrace_of_characterLift [CharZero F] [NeZero n] (D : LocalSplitData (projection σ)) :
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace G := borel _
    haveI : BorelSpace G := ⟨rfl⟩
    letI : MeasurableSpace (σ).Extension := borel _
    haveI : BorelSpace (σ).Extension := ⟨rfl⟩
    ∀ (ν : Measure (σ).Extension) [ν.IsHaarMeasure],
    ∃ (μ : Measure G) (_ : μ.IsHaarMeasure),
    ∀ {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (πt : Representation ℂ (σ).Extension V) (π : Representation ℂ G W)
      (hπt : IsAdmissible πt) (hπ : IsAdmissible π),
      IsKPCharacterLift hn κ H c D ε πt π →
    ∀ (ft : SchwartzBruhat (σ).Extension),
      (∀ y, ft y ≠ 0 → IsRegularSemisimple (projection σ y) ∧ ∃ x : G, projection σ y = x ^ n) →
    ∀ f : SchwartzBruhat G, (∀ x, f x = kpStarPullback hn κ H c ε ft x) →
      Character.distribution ν πt hπt ft =
        ((LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
          ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)) * Character.distribution μ π hπ f := by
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
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  intro ν _
  obtain ⟨μ, hμ, hvol⟩ := kpLocalSheetMeasure D ν
  have := BaseChange.generalLinear_isMulRightInvariant F r μ
  refine ⟨μ, hμ, ?_⟩
  intro V W _ _ _ _ πt π hπt hπ h ft hs f hf
  let C := (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ^ r *
    ((kpCharacterLiftConstant F r n c)⁻¹ : ℂ)
  obtain ⟨Φ, hp, hz⟩ := exists_kpStarDistribution hn κ H c ε D (Character.distribution μ π hπ) C
  refine (eq_of_hasLocalValue_of_support ν _ Φ ft ?_).trans (hp ft f hf)
  intro y hy
  obtain ⟨hr, x, hx⟩ := hs y hy
  rw [hx] at hr
  obtain ⟨_, _, hrel⟩ := h.2.2.2
  obtain ⟨a, b, ha, hb, he⟩ := hrel x hr
  have hv := kpRegularStarLocalValue hn κ H c ε D μ ν (Character.distribution μ π hπ)
    Φ C b x hr (fun t ht => hb t ht μ) (hvol _) (by
      intro u hu
      let g : SchwartzBruhat G := ⟨_, kpStarPullback_mem hn κ H c D ε u
        (fun z hz => (hu z hz).2) (kpRegularStarContinuity hn κ H c D)⟩
      exact ⟨g, fun _ => rfl, hp u g (fun _ => rfl)⟩)
  have hv' : HasLocalValue ν Φ (kpTwistedStarMap hn κ H c x) a := by
    convert hv using 1
    have hn0 : (LocalField.residueNormalizedAbsoluteValue F (n : F) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (AbsoluteValue.pos _ hn).ne'
    have hd := (kpWeylFactor_regular hr).1
    unfold C
    field_simp
    simpa only [div_eq_mul_inv, mul_comm] using he
  have hk : y * (kpTwistedStarMap hn κ H c x)⁻¹ ∈ (projection σ).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, projection_kpTwistedStarMap, hx, mul_inv_cancel]
  rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hk
  obtain ⟨z, hzy⟩ := hk
  have hzy' : inl σ z * kpTwistedStarMap hn κ H c x = y := by rw [hzy, inv_mul_cancel_right]
  rw [← hzy']
  exact ⟨_, BaseChange.hasCharacterValue_mul_left_of_scalar ha (h.2.1 z) ν,
    kpLocalValue_mul_left_of_haar ν Φ hv' (hz z)⟩

end Langlands.KazhdanPatterson
