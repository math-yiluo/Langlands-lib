import Langlands.Endoscopy.Tempered.ChartTransferStatement
import Langlands.TraceFormula.RigidOrbitalIntegral

/-! # Comparing a fixed family of Lie rows with the ordinary matching equations -/

noncomputable section
set_option autoImplicit false
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Generic MeasureTheory HarmonicAnalysis TraceFormula QuotientIntegration BaseChange Filter
attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h k i j l m n p

namespace ChartRows
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} {I : Type i}
    {T : TwistedTransferDatum.{g,i,j} G (MonoidHom.id G) I}

private theorem distribution_apply (h : Converges T) (γ : I) (f : SchwartzBruhat G) :
    distribution T h γ f = ordinarySum T γ f := by
  simp only [distribution, ordinarySum, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul, orbitalIntegralLinear_apply]

private theorem hits {γ : I} {f : SchwartzBruhat G} (h : ordinarySum T γ f ≠ 0) :
    ∃ j g, g⁻¹ * T.rep γ j * g ∈ Function.support f := by
  by_contra! hn
  apply h
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [orbitalIntegral_eq_zero_of_forall _ _ (fun g => not_not.mp (hn j g)), mul_zero]

private def evaluate (m : Σ S : Subgroup G, Σ a : MeasurableSpace (LeftQuotient S), @Measure _ a)
    (f : G → ℂ) : ℂ :=
  letI := m.2.1
  ∫ q, f q.out ∂m.2.2

variable {Y : Type} [TopologicalSpace Y] [MulAction G Y]

private theorem integral_eval {A : OrbitTerm μ Y} (c : A.GroupClass) (f : SchwartzBruhat G) :
    c.integral f = evaluate A.quotientMeasure (fun g => f (g⁻¹ * c.γ * g)) := by
  let := A.space
  change (∫ q, c.functionOnQuotient f q ∂A.ν) = ∫ q, f (q.out⁻¹ * c.γ * q.out) ∂A.ν
  apply integral_congr_ae
  exact Eventually.of_forall fun q => congrArg (c.functionOnQuotient f) q.out_eq.symm

omit [BorelSpace G] in
private theorem transported_eval (y w : G) (f : SchwartzBruhat G) :
    evaluate (transported T y w)
      (fun g => f (g⁻¹ * twistedConj (MonoidHom.id G) w y * g)) =
    orbitalIntegral y (T.quotientMeasure y) f := by
  refine Eq.trans ?_ (twistedOrbitalIntegral_twistedQuotientConj (MonoidHom.id G) w y
    (T.quotientMeasure y) f)
  let z := twistedConj (MonoidHom.id G) w y
  let η := (T.quotientMeasure y).map (twistedQuotientConj (MonoidHom.id G) w y)
  change (∫ q, f (q.out⁻¹ * z * q.out) ∂η) =
    ∫ q, twistedOrbitFunction (MonoidHom.id G) z f q ∂η
  apply integral_congr_ae
  exact Eventually.of_forall fun q =>
    congrArg (twistedOrbitFunction (MonoidHom.id G) z f) q.out_eq

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [AddCommGroup Y] [Module F Y] [SMulCommClass G F Y]
    {e : OpenPartialHomeomorph Y G} {t : Fˣ}

omit [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem orbit_chart (he : ConjugacyChart e) (x : Y) (z u : G)
    (hx : t ^ 2 • (u⁻¹ • x) ∈ e.source)
    (hz : e (t ^ 2 • (u⁻¹ • x)) = u⁻¹ * z * u) (g : G) :
    (t ^ 2 • (g⁻¹ • x) ∈ e.source ↔ g⁻¹ * z * g ∈ e.target) ∧
    (t ^ 2 • (g⁻¹ • x) ∈ e.source → e (t ^ 2 • (g⁻¹ • x)) = g⁻¹ * z * g) := by
  let k := u⁻¹ * g
  have hy : k⁻¹ • (t ^ 2 • (u⁻¹ • x)) = t ^ 2 • (g⁻¹ • x) := by
    rw [smul_comm k⁻¹, ← mul_smul]
    simp [k]
  have hg : k⁻¹ * e (t ^ 2 • (u⁻¹ • x)) * k = g⁻¹ * z * g := by
    rw [hz]
    simp [k, mul_assoc]
  have iff (y : Y) (h : y ∈ e.source) :
      g⁻¹ * z * g = e y ↔ t ^ 2 • (g⁻¹ • x) = y := by
    rw [← hg, he _ hx _ h k, hy]
  have eq (h : t ^ 2 • (g⁻¹ • x) ∈ e.source) := (iff _ h).2 rfl
  refine ⟨⟨fun h => (eq h).symm ▸ e.mapsTo h, fun h => ?_⟩, fun h => (eq h).symm⟩
  have hi := e.symm.mapsTo h
  rw [(iff _ hi).1 (e.right_inv h).symm]
  exact hi

theorem Corresponds.classes {d : ℕ} {γ : I} {A : OrbitRow μ Y}
    (h : Corresponds T e d γ t A) (he : ConjugacyChart e) :
    ∃ c : A.Classes, (∀ i, (c i).InChartAt e d t) ∧
      ∀ f : SchwartzBruhat G, A.groupValue c f = ordinarySum T γ f := by
  obtain ⟨σ, hσ⟩ := h
  have step (i : Fin A.count) :
      ∃ c : (A.term i).GroupClass, c.InChartAt e d t ∧ ∀ f : SchwartzBruhat G,
        c.weight * c.integral f = T.factor γ (T.rep γ (σ i)) *
          orbitalIntegral (T.rep γ (σ i)) (T.quotientMeasure (T.rep γ (σ i))) f := by
    obtain ⟨hw, w, hm, u, hx, hu⟩ := hσ i
    let y := T.rep γ (σ i)
    let z := twistedConj (MonoidHom.id G) w y
    have hs : MulAction.stabilizer G (A.term i).x = twistedCentralizer (MonoidHom.id G) z :=
      congrArg Sigma.fst hm
    let c : (A.term i).GroupClass :=
      ⟨z, T.factor γ y, fun g => by rw [hs]; rfl⟩
    refine ⟨c, ⟨hw, orbit_chart he _ z u hx hu⟩, fun f => ?_⟩
    rw [integral_eval, hm]
    exact congrArg (T.factor γ y * ·) (transported_eval (T := T) y w f)
  choose c hc hv using step
  exact ⟨c, hc, fun f => Fintype.sum_equiv σ _ _ fun i => hv i f⟩

end ChartRows

open ChartRows

theorem chartTransfer : ChartTransferStatement.{g,h,k,i,j,l,m,n,p} := by
  intro F _ _ _ _ G _ _ _ _ _ μ H _ _ _ _ _ _ ν K _ _ _ _ _ _ ρ I T L R hL hR
    Y Z P _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Q X A B e a b d r s he ha hb C _ c v v' U
    hv hv' h1 hU ht hlr hc
  have hV : v' ⁻¹' U ∈ 𝓝 ((1 : H), (1 : K)) :=
    hv'.preimage_mem_nhds (by rw [h1]; exact hU)
  obtain ⟨V, hv₁, W, hv₂, hsub⟩ := mem_nhds_prod_iff.1 hV
  refine ⟨v ⁻¹' U, hv.preimage_mem_nhds hU, V, hv₁, W, hv₂, ?_⟩
  intro t f m u z hf hu hz hmatch γ
  rw [map_sum]
  simp only [Distribution.tensor_apply_tensor, distribution_apply]
  by_cases hγ : c γ ∈ U
  · obtain ⟨q, hX, hA, hB⟩ := hc γ hγ t
    obtain ⟨x, hx, ex⟩ := hX.classes he
    obtain ⟨y, hy, ey⟩ := hA.classes ha
    obtain ⟨w, hw, ew⟩ := hB.classes hb
    simpa only [ex, ey, ew] using hmatch q x y w hx hy hw
  · have hzero : ordinarySum T γ f = 0 := by
      by_contra h
      obtain ⟨j, g, hgj⟩ := hits h
      exact hγ (by rw [← ht γ j g]; exact hf hgj)
    rw [hzero]
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    by_contra h
    obtain ⟨j, g, hgj⟩ := hits (left_ne_zero_of_mul h)
    obtain ⟨k, w, hwk⟩ := hits (right_ne_zero_of_mul h)
    exact hγ (by rw [← hlr γ j k g w]; exact hsub ⟨hu i hgj, hz i hwk⟩)

end Langlands.Endoscopy.Tempered
