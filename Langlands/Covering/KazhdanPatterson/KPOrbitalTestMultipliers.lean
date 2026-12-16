import Langlands.Covering.KazhdanPatterson.KPAntiGenuineTestDensity
import Langlands.Covering.KazhdanPatterson.KPRationalPowerOrbit

/-! # Orbital identities on a separating family of test functions -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open _root_.Topology _root_.MeasureTheory Filter TraceFormula QuotientIntegration Global
open scoped CompactlySupported Classical

variable {ι : Type*}
namespace KPGenuineOrbitFamily
variable {A G E : Type*} [CommGroup A] [Finite A] [Group G] [TopologicalSpace G]
  [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [MeasurableSpace E] [BorelSpace E]
  {p : E →* G} {κ : A →* E} {γ : ι → E} (D : KPGenuineOrbitFamily p κ γ)
local notation "Q" x => LeftQuotient (twistedCentralizer (MonoidHom.id _) x)
local notation:max "O" x:max => twistedOrbitFunction (MonoidHom.id _) x id
variable [∀ i, MeasurableSpace (Q (γ i))] [∀ i, BorelSpace (Q (γ i))]
  {ν : ∀ i, Measure (Q (γ i))}

/-- Kernel of the weighted orbital sum, with closure under dominated limits. -/
def orbitalKernel (hf : ∀ i, IsFiniteMeasureOnCompacts ((ν i).map (O (γ i)))) (c : ι → ℂ) :
    {N : Submodule ℂ C_c(E, ℂ) // kpTraceAntiGenuine.ClosedUnderDominatedLimits N} := by
  let F (f : C_c(E, ℂ)) (i : ι) := c i * ∫ q, f (O (γ i) q) ∂ν i
  have hi (f : C_c(E, ℂ)) (i : ι) : Integrable (fun q => f (O (γ i) q)) (ν i) := by
    have hc : Continuous (O (γ i)) := by
      apply continuous_quot_lift
      exact (continuous_inv.mul continuous_const).mul continuous_id
    exact (integrable_map_measure f.continuous.aestronglyMeasurable hc.measurable.aemeasurable).mp
      (f.integrable (μ := (ν i).map (O (γ i))))
  have hs (f : C_c(E, ℂ)) (i : ι) (hfi : F f i ≠ 0) : ∃ x, f x ≠ 0 ∧ IsConj (p (γ i)) (p x) := by
    by_contra hn'
    have hz (q : Q (γ i)) : f (O (γ i) q) = 0 := by
      induction q using Quotient.inductionOn with | h x =>
      by_contra hx
      apply hn'
      refine ⟨x⁻¹ * γ i * x, hx, p.map_isConj (isConj_iff.mpr ⟨x⁻¹, ?_⟩)⟩
      rw [inv_inv]
    exact hfi (by simp [F, hz])
  have hsumm (f : C_c(E, ℂ)) : Summable (F f) := by
    apply summable_of_hasFiniteSupport
    refine (D.finite _ f.hasCompactSupport).subset fun i hfi => ?_
    obtain ⟨x, hx, hx'⟩ := hs f i hfi
    exact ⟨x, subset_tsupport f hx, hx'⟩
  let N : Submodule ℂ C_c(E, ℂ) :=
    { carrier := {f | ∑' i, F f i = 0}
      zero_mem' := by simp [F]
      add_mem' := by
        intro a b ha hb
        change ∑' i, F a i = 0 at ha
        change ∑' i, F b i = 0 at hb
        have heq (i) : F (a + b) i = F a i + F b i := by
          simp only [F, CompactlySupportedContinuousMap.add_apply, integral_add (hi a i) (hi b i),
            mul_add]
        simp only [Set.mem_ofPred_eq, heq, (hsumm a).tsum_add (hsumm b), ha, hb, add_zero]
      smul_mem' := by
        intro z a ha
        change ∑' i, F a i = 0 at ha
        have heq (i) : F (z • a) i = z * F a i := by
          simp only [F, CompactlySupportedContinuousMap.smul_apply, smul_eq_mul, integral_const_mul]
          ring
        simp only [Set.mem_ofPred_eq, heq, tsum_mul_left, ha, mul_zero] }
  have hlim (u : ℕ → C_c(E, ℂ)) (v b : C_c(E, ℂ)) (hu : ∀ n, u n ∈ N)
      (hub : ∀ n x, ‖u n x‖ ≤ ‖b x‖) (huv : ∀ x, Tendsto (fun n => u n x) atTop (𝓝 (v x))) :
      v ∈ N := by
    let s := (D.finite _ (v.hasCompactSupport.union b.hasCompactSupport)).toFinset
    have hv : ∑' i, F v i = ∑ i ∈ s, F v i := by
      apply tsum_eq_sum
      intro i his
      by_contra hi'
      obtain ⟨x, hx, hx'⟩ := hs v i hi'
      exact his ((Set.Finite.mem_toFinset _).mpr ⟨x, Or.inl (subset_tsupport v hx), hx'⟩)
    have hz (n) : ∑ i ∈ s, F (u n) i = 0 := by
      refine Eq.trans (tsum_eq_sum (f := F (u n)) (s := s) ?_).symm (hu n)
      intro i his
      by_contra hi'
      obtain ⟨x, hx, hx'⟩ := hs (u n) i hi'
      have hb : b x ≠ 0 := norm_pos_iff.mp ((norm_pos_iff.mpr hx).trans_le (hub n x))
      exact his ((Set.Finite.mem_toFinset _).mpr ⟨x, Or.inr (subset_tsupport b hb), hx'⟩)
    have hl : Tendsto (fun n => ∑ i ∈ s, F (u n) i) atTop (𝓝 (∑ i ∈ s, F v i)) := by
      refine tendsto_finsetSum _ fun i _ => tendsto_const_nhds.mul ?_
      exact tendsto_integral_of_dominated_convergence (fun q => ‖b (O (γ i) q)‖)
        (fun n => (hi (u n) i).aestronglyMeasurable) (hi b i).norm
        (fun n => Eventually.of_forall fun q => hub n _) (Eventually.of_forall fun q => huv _)
    simp_rw [hz] at hl
    exact hv.trans (tendsto_nhds_unique hl tendsto_const_nhds)
  exact ⟨N, hlim⟩

omit [Finite A] [TopologicalSpace G] in
theorem mem_orbitalKernel (hf : ∀ i, IsFiniteMeasureOnCompacts ((ν i).map (O (γ i))))
    (c : ι → ℂ) (f : C_c(E, ℂ)) : f ∈ (D.orbitalKernel hf c).val ↔
    ∑' i, c i * orbitalIntegral (γ i) (ν i) f = 0 := by
  have he (i : ι) : twistedOrbitFunction (MonoidHom.id E) (γ i) f = f ∘ O (γ i) := by
    funext q
    induction q using Quotient.inductionOn with | h x => rfl
  simp only [orbitalIntegral, twistedOrbitalIntegral, he]
  rfl

include D in
/-- Compact projection support bounds the indices for the entire sequence
of approximations used in `kpTraceAntiGenuine.mem_of_multipliers`. -/
theorem vanish_of_multipliers (ε : FaithfulCoefficientCharacter A)
    (hp : IsQuotientMap p) (hκ : ∀ x y, p x = p y → ∃ a, x = κ a * y)
    (hf : ∀ i, IsFiniteMeasureOnCompacts ((ν i).map (O (γ i)))) {c : ι → ℂ}
    {T : Set C_c(E, ℂ)} (ht : ∀ f ∈ T, kpTraceAntiGenuine κ ε f) (hn : ∀ x, ∃ f ∈ T, f x ≠ 0)
    {R : Subalgebra ℝ C(G, ℝ)} (hR : R.SeparatesPoints)
    (hm : ∀ f ∈ T, ∀ g ∈ R, ∑' i, c i * orbitalIntegral (γ i) (ν i)
      (fun x => g (p x) • f x) = 0) (h : C_c(E, ℂ)) (hh : kpTraceAntiGenuine κ ε h) :
    ∑' i, c i * orbitalIntegral (γ i) (ν i) h = 0 := by
  apply (D.mem_orbitalKernel hf c h).mp
  refine hh.mem_of_multipliers hp hκ ht hn (D.orbitalKernel hf c).val
    (D.orbitalKernel hf c).property hR ?_
  intro f hft g hgr
  exact (D.mem_orbitalKernel hf c _).mpr (hm f hft g hgr)

end KPGenuineOrbitFamily

namespace KPTraceCoverData
open BaseChange
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
variable {K : Type} [Field K] [NumberField K] {r n : ℕ} {c : ℤ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPTraceCoverData hζ r c) (B : BlockShape r)
local notation "E" => C.datum.cocycle.Extension
local notation "P" => kpNumberFieldAdelicProjection C.datum
local notation "κ" => inl C.datum.cocycle
local notation "Y" => fun x : B.Levi K => C.rationalLift (B.leviEmbedding K (x ^ n))

/-- In the power orbit identity it suffices to test against a nonvanishing
family times a separating real algebra on the adelic linear group. -/
theorem powerOrbitVanishing_of_multipliers (hr : 1 < r) (h1 : KPMezoAssumptionOne n r c)
    (hB : B.length = 1) (x : ι → B.Levi K)
    (hx : Function.Injective fun i => KPLeviClass.mk B (x i ^ n)) (d : ι → ℂ) :
    letI := C.topology
    letI := C.datum.adelicTopology
    letI : MeasurableSpace E := borel E
    ∀ (ν : ∀ i, Measure (LeftQuotient (twistedCentralizer (MonoidHom.id E) ((Y) (x i))))),
      (∀ i, ν i ≠ 0) →
      (∀ i, IsFiniteMeasureOnCompacts ((ν i).map
        (twistedOrbitFunction (MonoidHom.id E) ((Y) (x i)) id))) →
      ∀ T : Set C_c(E, ℂ), (∀ f ∈ T, kpTraceAntiGenuine κ C.ε f) → (∀ z, ∃ f ∈ T, f z ≠ 0) →
      ∀ R : Subalgebra ℝ C(AdelicGL K r, ℝ), R.SeparatesPoints →
      (∀ f ∈ T, ∀ g ∈ R, ∑' i, d i * orbitalIntegral ((Y) (x i)) (ν i)
        (fun z => g (P z) • f z) = 0) → C.PowerOrbitVanishing B x d := by
  let := C.topology
  let := C.group
  let := C.datum.adelicTopology
  let := C.datum.adelic_isTopologicalGroup C.levels
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  intro ν hn hf T hT hne R hR hm
  have hp : IsQuotientMap P :=
    (kpNumberFieldAdelicProjection_isOpenMap C.datum C.levels C.proj).isQuotientMap
      (kpNumberFieldAdelicProjection_continuous C.datum C.levels C.proj)
      (kpNumberFieldAdelicProjection_surjective C.datum)
  have hk (z w : E) (he : P z = P w) : ∃ a, z = κ a * w := by
    have he' := (kpNumberFieldAdelicProjection_eq_one_iff C.datum (z * w⁻¹)).mp
      (by rw [map_mul, map_inv, he, mul_inv_cancel])
    exact ⟨_, (mul_inv_eq_iff_eq_mul.mp he')⟩
  exact ⟨ν, hn, hf, (C.powerOrbitFamily B hr h1 hB x hx).vanish_of_multipliers
    C.ε hp hk hf hT hne hR hm⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
