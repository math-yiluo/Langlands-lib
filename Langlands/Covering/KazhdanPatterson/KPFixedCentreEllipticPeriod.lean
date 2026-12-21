import Langlands.Covering.KazhdanPatterson.KPFixedCentrePeriodicNeighborhood
import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticValue
import Langlands.Covering.KazhdanPatterson.KPEllipticTorusCompactWindow
import Langlands.Covering.KazhdanPatterson.KPTraceGeometricSum
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.BaseChange.RegularCentralizer

/-! # Periodic tests on regular elliptic powers -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.KazhdanPatterson
open BaseChange JacquetLanglands _root_.MeasureTheory HarmonicAnalysis Hecke
open NormalizedTwoCocycle.Extension (projection projection_surjective)
open scoped _root_.Topology
attribute [local instance] trivialCoefficientAction

variable {F : Type} [Field F] {r n : ℕ}
local notation "G" => GeneralLinear r F

private theorem power_root {x a : G} {k l t : ℕ}
    (hx : IsRegularElliptic (x ^ l)) (ha : x ^ l = a ^ n) (he : k*l = 1 + n*t) :
    ∃ y : G, x = y ^ n := by
  have hx' : x ∈ glCentralizer (x ^ l) := by
    rw [glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact ((Commute.refl x).pow_right l).eq
  have ha' : a ∈ glCentralizer (x ^ l) := by
    rw [ha,glCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact ((Commute.refl a).pow_right n).eq
  have hc : Commute a x := congrArg Subtype.val (glCentralizer_mul_comm hx.1 ⟨a,ha'⟩ ⟨x,hx'⟩)
  refine ⟨a ^ k * (x ^ t)⁻¹,?_⟩
  rw [((hc.pow_left k).pow_right t).inv_right.mul_pow, inv_pow, ← pow_mul,
    Nat.mul_comm k n, pow_mul, ← ha, ← pow_mul, Nat.mul_comm l k, he, pow_add,
    pow_one, ← pow_mul, Nat.mul_comm t n, mul_inv_cancel_right]

variable (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))

/-- The coprime powers of a periodic coset project entirely to regular elliptic
powers of degree `n`, the degree of the cover. -/
def IsKPEllipticPeriod [TopologicalSpace σ.Extension] (K : OpenSubgroup σ.Extension)
    (g : σ.Extension) (z : Subgroup.center σ.Extension) (m : ℕ) : Prop :=
  1 < m ∧ HasKPCosetPeriod K g z.val m ∧
  ∀ k : ℕ, k.Coprime m → ∀ u ∈ K, g ^ k * u ∈ kpEllipticPowerLocus σ

private theorem mul_center_power [CharZero F] {g : σ.Extension} (hg : g ∈ kpEllipticPowerLocus σ)
    (z : Subgroup.center σ.Extension) : z.val ^ n * g ∈ kpEllipticPowerLocus σ := by
  have hz : projection σ z.val ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro y
    obtain ⟨v,rfl⟩ := projection_surjective σ y
    rw [← map_mul, ← map_mul,Subgroup.mem_center_iff.mp z.property]
  obtain ⟨he,x,hx⟩ := hg
  have hc : Commute (projection σ z.val) x := (Subgroup.mem_center_iff.mp hz x).symm
  change IsRegularElliptic (projection σ _) ∧ ∃ x : G, projection σ _ = x ^ n
  rw [map_mul,map_pow]
  refine ⟨isRegularElliptic_center_mul he ⟨_,(Subgroup.center G).pow_mem hz n⟩,
    projection σ z.val * x,?_⟩
  rw [hc.mul_pow,hx]

theorem isKPEllipticPeriod_of_coset [CharZero F] [TopologicalSpace σ.Extension]
    {K : OpenSubgroup σ.Extension} {g : σ.Extension} {m : ℕ} {z : Subgroup.center σ.Extension}
    (hm : 1 < m) (hn : n ∣ m) (h : HasKPCosetPeriod K g (z.val ^ n) m)
    (hg : ∀ u ∈ K, g * u ∈ kpEllipticPowerLocus σ) : IsKPEllipticPeriod σ K g (z ^ n) m := by
  refine ⟨hm,h,?_⟩
  intro k hk u hu
  obtain ⟨l,q,he,v,hv,hp⟩ := h.return_pow ((Subgroup.center _).pow_mem z.property n) hm hk hu
  have hy : (g ^ k * u) ^ l ∈ kpEllipticPowerLocus σ := by
    rw [hp, ← pow_mul, Nat.mul_comm n q, pow_mul]
    exact mul_center_power σ (hg v hv) (z ^ q)
  obtain ⟨hy,a,ha⟩ := hy
  rw [map_pow] at hy ha
  obtain ⟨t,ht⟩ := dvd_mul_of_dvd_left hn q
  rw [ht] at he
  exact ⟨kpTrace_elliptic_of_power _ hy,power_root hy ha he⟩


section Compact
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem isKPCompactModuloCentre_of_regularElliptic (D : LocalSplitData (projection σ))
    (hn : (n : F) ≠ 0) (hr : 0 < r) {g : σ.Extension} (hg : IsRegularElliptic (projection σ g)) :
    letI := D.topology
    IsKPCompactModuloCentre g := by
  let := D.topology
  let L := Subgroup.comap (projection σ) (glCentralizer (projection σ g))
  have hL : g ∈ L := by
    change projection σ g ∈ glCentralizer (projection σ g)
    rw [glCentralizer_eq_centralizer,Subgroup.mem_centralizer_singleton_iff]
  obtain ⟨K,hK,hrep⟩ := exists_isCompact_scalar_mul_glCentralizer hr (projection σ g) hg
  refine ⟨_, (isCompact_ellipticTorusCompactWindow σ _ D hn hK).image
    (continuous_subtype_val (p := (· ∈ L))),?_⟩
  intro i
  obtain ⟨w,hw,z,hz,he⟩ := ellipticTorusCompactWindow_meets_central_cosets σ _
    (fun a => Subtype.ext a.property) hrep ⟨g ^ i, L.pow_mem hL i⟩
  exact ⟨w.val,⟨w,hw,rfl⟩,⟨z.val,hz⟩,congrArg Subtype.val he⟩

end Compact

section Tests
variable {B : Type} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    (K : OpenSubgroup B)
    (hK : IsCompact (K : Set B)) (g : B)

theorem kpCosetTest_support {U : Set B} (h : ∀ u ∈ K, g * u ∈ U) :
    Function.support (TestFunction.leftTranslate g (TestFunction.subgroupIndicator K hK)) ⊆ U := by
  intro y hy
  have hu : g⁻¹ * y ∈ K := by
    by_contra hn
    exact hy (Set.indicator_of_notMem hn _)
  simpa using h _ hu

private theorem cosetTest_mass [MeasurableSpace B] [BorelSpace B] (μ : Measure B) [μ.IsHaarMeasure] :
    (∫ y, TestFunction.leftTranslate g (TestFunction.subgroupIndicator K hK) y ∂μ) ≠ 0 := by
  change (∫ y, TestFunction.subgroupIndicator K hK (g⁻¹ * y) ∂μ) ≠ 0
  rw [integral_mul_left_eq_self]
  simp only [TestFunction.subgroupIndicator_apply,integral_indicator K.isOpen.measurableSet,
    setIntegral_const, Complex.real_smul, mul_one]
  exact HeckeAlgebra.compactOpen_complex_mass_ne_zero μ K hK
end Tests

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Nonvanishing at a normalized star gives a periodic coset test with
nonzero trace and with all its coprime translates over elliptic powers. -/
theorem exists_kpEllipticPeriod_of_star [CharZero F] [NeZero n] (hr : 0 < r)
    (hn : (n : F) ≠ 0) (κ : CentralTwoCocycle G (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) :
    let T := κ.pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection T),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace T.Extension := borel _
    haveI : BorelSpace T.Extension := ⟨rfl⟩
    ∀ (μ : Measure T.Extension) [μ.IsHaarMeasure] {V : Type} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ T.Extension V) (ha : IsAdmissible ρ),
    HasKPEllipticStarValue hn κ H c ρ ha →
    ∃ (K : OpenSubgroup T.Extension) (hK : IsCompact (K : Set T.Extension))
      (g : T.Extension) (z : Subgroup.center T.Extension) (m : ℕ),
      IsKPEllipticPeriod T K g z m ∧ Character.distribution μ ρ ha
        (TestFunction.leftTranslate g (TestFunction.subgroupIndicator K hK)) ≠ 0 := by
  intro T D
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace T.Extension := borel _
  have : BorelSpace T.Extension := ⟨rfl⟩
  intro μ hμ V _ _ ρ ha hstar
  obtain ⟨y,hy,a,ha₀,hval⟩ := hstar
  let g := kpTwistedStarMap hn κ H c y
  have hO : kpEllipticPowerLocus T ∈ 𝓝 g := by
    rw [← kpRegularStarOpen hn κ H c D y hy.1, Filter.mem_map]
    apply Filter.mem_of_superset ((isOpen_regularElliptic F r).preimage
      (continuous_id.pow n) |>.mem_nhds (show IsRegularElliptic (y ^ n) from hy))
    intro t ht
    change IsRegularElliptic (projection (κ.pointwiseMul (determinantTwist H c)) (kpTwistedStarMap hn κ H c t)) ∧
      ∃ x : G, projection (κ.pointwiseMul (determinantTwist H c)) (kpTwistedStarMap hn κ H c t) = x ^ n
    simp only [projection_kpTwistedStarMap]
    exact ⟨ht,t,rfl⟩
  obtain ⟨U,hU,hu,htrace⟩ := hval μ
  have hc := isKPCompactModuloCentre_of_regularElliptic T D hn hr (g := g) (mem_of_mem_nhds hO).1
  obtain ⟨K,hK,hsub,m,hm,hdiv,z,hper⟩ := hc.neighborhood (Filter.inter_mem hO (hU.mem_nhds hu))
    (NeZero.pos n)
  refine ⟨K,hK,g,z ^ n,m,isKPEllipticPeriod_of_coset T (z := z) hm hdiv hper
    (fun u hu => (hsub u hu).1),?_⟩
  rw [htrace _ (kpCosetTest_support K hK g (fun u hu => (hsub u hu).2))]
  exact mul_ne_zero ha₀ (cosetTest_mass K hK g μ)

section Finiteness
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- Summability on elliptic power tests suffices for finite support on the
periodic coset, for a family with a common central character. -/
theorem IsKPEllipticPeriod.finite [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
    [T2Space σ.Extension] [LocallyCompactSpace σ.Extension] [TotallyDisconnectedSpace σ.Extension]
    [MeasurableSpace σ.Extension] [BorelSpace σ.Extension] (μ : Measure σ.Extension) [μ.IsHaarMeasure]
    {K : OpenSubgroup σ.Extension} (hK : IsCompact (K : Set σ.Extension)) {g : σ.Extension}
    {z : Subgroup.center σ.Extension} {m : ℕ} (h : IsKPEllipticPeriod σ K g z m)
    {I : Type*} {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (π : ∀ i, Representation ℂ σ.Extension (V i)) (ha : ∀ i, IsAdmissible (π i))
    (ω : Subgroup.center σ.Extension →* ℂˣ) (hz : ∀ i (w : Subgroup.center σ.Extension) x, π i w.val x = (ω w : ℂ) • x)
    {c : I → ℂ} {b : ℝ} (hb : 0 < b) (hc : ∀ i, c i ≠ 0 → b ≤ ‖c i‖)
    (hs : ∀ f : SchwartzBruhat σ.Extension, Function.support f ⊆ kpEllipticPowerLocus σ →
      Summable (fun i => c i * Character.distribution μ (π i) (ha i) f)) :
    {i | c i ≠ 0 ∧ Character.distribution μ (π i) (ha i)
      (TestFunction.leftTranslate g (TestFunction.subgroupIndicator K hK)) ≠ 0}.Finite := by
  have : NeZero m := ⟨(lt_trans Nat.zero_lt_one h.1).ne'⟩
  exact h.2.1.finite μ hK π ha (ω z).ne_zero (fun i => hz i z) hb hc
    (fun k _ hk => hs _ (kpCosetTest_support K hK _ (h.2.2 k hk)))
end Finiteness

end Langlands.KazhdanPatterson
