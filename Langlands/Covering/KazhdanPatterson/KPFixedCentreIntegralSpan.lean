import Langlands.Covering.KazhdanPatterson.KPFixedCentreCyclotomicSpan
import Langlands.Covering.KazhdanPatterson.KPFixedCentrePeriodSpan

/-! # Integral character tests on the elliptic power locus -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis Hecke TestFunction
open NormalizedTwoCocycle.Extension (projection)
open Classification (HasScalarCharacter)
open scoped Classical

variable {I : Type*}

section Tests
variable {G : Type} [TopologicalSpace G] {U : Set G} {χ : I → Distribution G}

/-- The tests supported in `U` are spanned by tests with this support
restriction having integer values under every distribution in the family. -/
def HasKPIntegralSpan (U : Set G) (χ : I → Distribution G) : Prop :=
  SchwartzBruhat.supportedIn U ≤ Submodule.span ℂ {f : SchwartzBruhat G |
    Function.support f ⊆ U ∧ ∀ i, ∃ m : ℤ, χ i f = m}

/-- The detection of a nonzero restriction can be made integral for the entire family. -/
theorem HasKPIntegralSpan.detect (h : HasKPIntegralSpan U χ) {p : Distribution G}
    (hp : ∃ f : SchwartzBruhat G, Function.support f ⊆ U ∧ p f ≠ 0) :
    ∃ f : SchwartzBruhat G, Function.support f ⊆ U ∧ (∀ i, ∃ m : ℤ, χ i f = m) ∧ p f ≠ 0 := by
  obtain ⟨f,hf,hp⟩ := hp
  by_contra! hn
  have hle : SchwartzBruhat.supportedIn U ≤ LinearMap.ker p :=
    h.trans (Submodule.span_le.mpr fun g hg => LinearMap.mem_ker.mpr (hn g hg.1 hg.2))
  exact hp (hle (show f ∈ SchwartzBruhat.supportedIn U from hf))

variable [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]

/-- A common scalar for the period suffices to normalize all the actions.
Zero distributions may be included, even without a representation. -/
theorem HasKPCosetPeriod.mem_integral_span {K : OpenSubgroup G} {g z : G} {m : ℕ}
    (h : HasKPCosetPeriod K g z m) (hm : 1 < m) (hK : IsCompact (K : Set G))
    (hs : ∀ k : ℕ, k.Coprime m → ∀ u ∈ K, g ^ k * u ∈ U)
    (μ : Measure G) [μ.IsHaarMeasure] {a : ℂ} (ha : a ≠ 0)
    (hc : ∀ i, χ i ≠ 0 → ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
      (π : Representation ℂ G V) (hπ : IsAdmissible π),
      (∀ x, π z x = a • x) ∧ χ i = Character.distribution μ π hπ) :
    leftTranslate g (subgroupIndicator K hK) ∈ Submodule.span ℂ {f : SchwartzBruhat G |
      Function.support f ⊆ U ∧ ∀ i, ∃ l : ℤ, χ i f = l} := by
  have hm' := lt_trans Nat.zero_lt_one hm
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq a hm'
  have hw₀ : w ≠ 0 := fun he => ha (hw.symm.trans (by rw [he,zero_pow hm'.ne']))
  let b := (μ.real (K : Set G) : ℂ)
  have hb : b ≠ 0 := HeckeAlgebra.compactOpen_complex_mass_ne_zero μ K hK
  let f := fun k : ℕ => (w⁻¹ ^ k * b⁻¹) • leftTranslate (g ^ k) (subgroupIndicator K hK)
  have ht (i : I) : IsKPCyclotomicTrace m (fun k => χ i (f k)) := by
    by_cases hi : χ i = 0
    · exact ⟨∅,fun _ => 0,by simp,by simp [hi]⟩
    obtain ⟨V,_,_,π,hπ,hz,he⟩ := hc i hi
    let := hπ.2 K
    have hA : (w⁻¹ • h.action π) ^ m = 1 := by
      rw [smul_pow,inv_pow,hw,h.scalar_pow π hz,smul_smul,inv_mul_cancel₀ ha,one_smul]
    convert IsKPCyclotomicTrace.of_end _ hA using 1
    funext k
    unfold f b
    rw [he,map_smul,smul_eq_mul,h.character π μ hK hπ k,mul_assoc,inv_mul_cancel_left₀ hb,
      smul_pow,map_smul,smul_eq_mul]
  apply (Submodule.smul_mem_iff _ (mul_ne_zero (pow_ne_zero 1 (inv_ne_zero hw₀)) (inv_ne_zero hb))).mp
  have he : f 1 = (w⁻¹ ^ 1 * b⁻¹) • leftTranslate g (subgroupIndicator K hK) := by simp [f]
  rw [← he]
  refine Submodule.span_mono ?_ (IsKPCyclotomicTrace.mem_integral_span hm f χ ht)
  rintro y ⟨hy,hi⟩
  refine ⟨?_,hi⟩
  have hle : Submodule.span ℂ {y | ∃ k < m, k.Coprime m ∧ y = f k} ≤ SchwartzBruhat.supportedIn U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k,_,hcop,rfl⟩
    exact (SchwartzBruhat.supportedIn U).smul_mem _ (kpCosetTest_support K hK _ (hs k hcop))
  exact hle hy
end Tests

attribute [local instance] trivialCoefficientAction
variable {F : Type} [Field F] {n r : ℕ} [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [NeZero n]
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace

/-- Simultaneously integral character tests span all tests supported above
regular elliptic powers, for any family with fixed central character. -/
theorem hasKPIntegralSpan_of_fixedCentre (D : LocalSplitData (projection σ))
    (hn : (n : F) ≠ 0) (hr : 0 < r) (Ω : Subgroup.center σ.Extension →* ℂˣ) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (χ : I → Distribution σ.Extension),
      (∀ i, χ i ≠ 0 → ∃ (V : Type) (_ : AddCommGroup V) (_ : Module ℂ V)
        (π : Representation ℂ σ.Extension V) (hπ : IsAdmissible π),
        HasScalarCharacter π (Subgroup.center _).subtype Ω ∧ χ i = Character.distribution μ π hπ) →
      HasKPIntegralSpan (kpEllipticPowerLocus σ) χ := by
  let := D.topology
  let := D.isTopologicalGroup
  let := D.t2Space
  let := D.locallyCompactSpace
  let := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  intro μ _ χ hc
  unfold HasKPIntegralSpan
  rw [← kpEllipticPeriodSpan_eq σ D hn hr]
  apply Submodule.span_le.mpr
  rintro _ ⟨K,hK,g,z,m,hper,rfl⟩
  refine hper.2.1.mem_integral_span hper.1 hK hper.2.2 μ (Ω z).ne_zero ?_
  intro i hi
  obtain ⟨V,_,_,π,hπ,hz,he⟩ := hc i hi
  exact ⟨V,_,_,π,hπ,hz z,he⟩

end Langlands.KazhdanPatterson
