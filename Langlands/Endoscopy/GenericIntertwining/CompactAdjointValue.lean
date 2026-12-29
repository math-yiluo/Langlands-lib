import Langlands.Endoscopy.GenericIntertwining.BlockHolomorphicReturn
import Langlands.Endoscopy.GenericIntertwining.ReflectedEntry

noncomputable section
open Filter Topology MeasureTheory
open scoped ComplexConjugate
namespace Langlands.Endoscopy.GenericIntertwining
open Aubert.General
variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {K M : Subgroup G} {P Q : LeviParabolic M} {π : ℂ → Representation ℂ M V}
    {J : ∀ z, (P.toParabolic.ind (π z)).IntertwiningMap (Q.toParabolic.ind (π z))}
    {L : ∀ z, (Q.toParabolic.ind (π z)).IntertwiningMap (P.toParabolic.ind (π z))}

theorem LeviParabolic.HolomorphicEntryAt.analytic_test {t : ℂ}
    (h : P.HolomorphicEntryAt Q K π J t)
    {ℓ : ∀ z, Module.Dual ℂ (Q.toParabolic.sections (π z))}
    (hℓ : Q.AnalyticTestAt K π ℓ t)
    {f : ∀ z, P.toParabolic.sections (π z)} (hf : P.Flat K π f) :
    AnalyticAt ℂ (fun z => ℓ z (J z (f z))) t := by
  obtain ⟨n, a, g, ha, hg, he⟩ := h f hf
  have hv : AnalyticAt ℂ (fun z => ∑ i, a i z * ℓ z (g i z)) t :=
    Finset.analyticAt_fun_sum _ fun i _ => (ha i).mul (hℓ _ (hg i))
  apply hv.congr
  filter_upwards [he] with z hz
  simp only [hz, map_sum, map_smul, smul_eq_mul]

variable [MeasurableSpace G] [BorelSpace G] [T2Space G]
    {μ : Measure G} [IsFiniteMeasureOnCompacts μ] {ρ : Representation ℂ M V}

namespace LeviParabolic

private theorem inner_integrable (hk : IsCompact (K : Set G)) (b : InvariantPositiveForm ρ)
    {σ τ : Representation ℂ M V} (f : P.toParabolic.sections σ) (g : P.toParabolic.sections τ) :
    IntegrableOn (fun k => b.inner (P.toParabolic.eval σ f k) (P.toParabolic.eval τ g k))
      (K : Set G) μ := by
  have h {σ : Representation ℂ M V} (x : P.toParabolic.sections σ) :
      IsLocallyConstant (P.toParabolic.eval σ x) :=
    Induction.eval_isLocallyConstant P.P
      (twist P.toParabolic.half.toMonoidHom (σ.comp P.split.projection)) x
  exact ((h f).comp₂ (h g) b.inner).continuous.continuousOn.integrableOn_compact hk

/-- The fixed section is in the first argument. The second section can
belong to a different inducing fiber on the same carrier. -/
def compactTest (P : LeviParabolic M) (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (hk : IsCompact (K : Set G)) (b : InvariantPositiveForm ρ) {σ : Representation ℂ M V}
    (f : P.toParabolic.sections σ) (τ : Representation ℂ M V) :
    Module.Dual ℂ (P.toParabolic.sections τ) where
  toFun g := ∫ k in (K : Set G), b.inner (P.toParabolic.eval σ f k) (P.toParabolic.eval τ g k) ∂μ
  map_add' g g' := by
    change (∫ k in (K : Set G), b.inner (P.toParabolic.eval σ f k)
      (P.toParabolic.eval τ g k + P.toParabolic.eval τ g' k) ∂μ) = _
    simp only [FiniteTensor.InvariantPositiveFormProof.core_inner_add_right]
    exact integral_add (inner_integrable (P := P) hk b f g) (inner_integrable (P := P) hk b f g')
  map_smul' a g := by
    change (∫ k in (K : Set G), b.inner (P.toParabolic.eval σ f k)
      (a • P.toParabolic.eval τ g k) ∂μ) = _
    simp only [FiniteTensor.InvariantPositiveFormProof.core_inner_smul_right, integral_const_mul]
    rfl

theorem compactTest_analytic (P : LeviParabolic M) (hk : IsCompact (K : Set G))
    (b : InvariantPositiveForm ρ) {σ : Representation ℂ M V} (f : P.toParabolic.sections σ)
    (t : ℂ) : P.AnalyticTestAt K π (fun z => P.compactTest μ hk b f (π z)) t := by
  intro g hg
  have he (z : ℂ) : P.compactTest μ hk b f (π z) (g z) = P.compactTest μ hk b f (π t) (g t) := by
    apply setIntegral_congr_fun hk.measurableSet
    intro k hk'
    exact congrArg (b.inner _) (hg z t k hk')
  exact (analyticAt_const (v := P.compactTest μ hk b f (π t) (g t))).congr
    (Eventually.of_forall fun z => (he z).symm)

end LeviParabolic

theorem IsCompactAdjoint.specialize (hk : IsCompact (K : Set G)) (b : InvariantPositiveForm ρ)
    (hp : P.HasFlatExtensions K π) (hq : Q.HasFlatExtensions K π)
    (hj : P.MeromorphicEntry Q K π J) (hl : Q.MeromorphicEntry P K π L)
    (aj : P.HolomorphicEntryAt Q K π J 0) (al : Q.HolomorphicEntryAt P K π L 0)
    {a : ℂ} (h : ∃ᶠ z in 𝓝[≠] a,
      IsCompactAdjoint K μ b P Q (π z) (π (-conj z)) (J z) (L (-conj z))) :
    IsCompactAdjoint K μ b P Q (π 0) (π 0) (J 0) (L 0) := by
  intro f₀ g₀
  obtain ⟨f, hf, rfl⟩ := hp 0 f₀
  obtain ⟨g, hg, rfl⟩ := hq 0 g₀
  let x (z : ℂ) := Q.compactTest μ hk b (g 0) (π z) (J z (f z))
  let y (z : ℂ) := P.compactTest μ hk b (f 0) (π z) (L z (g z))
  have hx : ∀ z, MeromorphicAt x z := fun z =>
    hj.test (Q.compactTest_analytic (μ := μ) hk b (g 0) z) hf
  have hy : ∀ z, MeromorphicAt y z := fun z =>
    hl.test (P.compactTest_analytic (μ := μ) hk b (f 0) z) hg
  have tx : ContinuousAt x 0 :=
    (aj.analytic_test (Q.compactTest_analytic (μ := μ) hk b (g 0) 0) hf).continuousAt
  have ty : ContinuousAt y 0 :=
    (al.analytic_test (P.compactTest_analytic (μ := μ) hk b (f 0) 0) hg).continuousAt
  have ex (z : ℂ) : conj (x z) = ∫ k in (K : Set G), b.inner
      (Q.toParabolic.eval _ (J z (f z)) k) (Q.toParabolic.eval _ (g (-conj z)) k) ∂μ := by
    change conj (∫ k in (K : Set G), b.inner (Q.toParabolic.eval _ (g 0) k)
      (Q.toParabolic.eval _ (J z (f z)) k) ∂μ) = _
    rw [← integral_conj]
    apply setIntegral_congr_fun hk.measurableSet
    intro k hmem
    dsimp only
    rw [b.conj_inner_symm, hg 0 (-conj z) k hmem]
  have he : ∀ᶠ z in 𝓝[≠] a, x z = conj (y (-conj z)) := by
    apply ((hx a).frequently_eq_iff_eventuallyEq
      (SmoothModel.Wall.meromorphic_reflect (x := a) (hy _))).mp
    refine h.mono fun z hz => ?_
    apply (starRingEnd ℂ).injective
    change conj (x z) = conj (conj (y (-conj z)))
    rw [Complex.conj_conj, ex z, hz (f z) (g (-conj z))]
    apply setIntegral_congr_fun hk.measurableSet
    intro k hmem
    exact congrArg (fun v => b.inner v _) (hf z 0 k hmem)
  have hv : x 0 = conj (y 0) := by
    simpa only [map_zero, neg_zero] using
      SmoothModel.Wall.eq_reflect_of_meromorphic hx hy he tx (by simpa using ty)
  have hx0 := ex 0
  rw [map_zero, neg_zero, hv, Complex.conj_conj] at hx0
  exact hx0.symm

end Langlands.Endoscopy.GenericIntertwining
