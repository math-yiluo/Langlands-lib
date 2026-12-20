import Langlands.Endoscopy.Generic.PrincipalRows
import Langlands.Endoscopy.Generic.TwistedChartTransferProof
import Langlands.Endoscopy.Tempered.OrbitMatchingProof

/-! # The common codimension in principal transfer -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory MeasureTheory.Measure HarmonicAnalysis TraceFormula QuotientIntegration
  Tempered BaseChange Filter ActionOrbital
open scoped _root_.Topology

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe g h x i r f z k l y a b

private theorem presented_sum {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {F : Type f} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {X : Type x} [AddCommGroup X] [Module F X] [FiniteDimensional F X]
    [TopologicalSpace X] [IsModuleTopology F X] [MulAction H X]
    {e : OpenPartialHomeomorph X H} {J : Type r} [Fintype J]
    {o : J → Option (ChartOrbit ν e)} {κ : J → ℂ} {t : Fˣ} {d rank : ℕ}
    {a : ℂ} {A : OrbitRow ν X} (hr : Module.finrank F X = d + rank)
    (hp : ChartOrbit.Presents o κ t d a A) (x : SchwartzBruhat X) :
    ((dilationRadius t ^ 2) ^ rank)⁻¹ * (a * A.value x) =
      ∑ j, κ j * ((o j).elim 0 fun p => p.eval (regularDilation d t x)) := by
  obtain ⟨ι, hz, hi⟩ := hp
  rw [OrbitRow.value, LinearMap.sum_apply, Finset.mul_sum, Finset.mul_sum]
  refine Fintype.sum_of_injective ι ι.injective _ _ (fun j hj => ?_) (fun m => ?_)
  · simp [hz j hj]
  · obtain ⟨p, hι, hk, σ, hσ, hor⟩ := hi m
    let := (A.term m).space
    have ht : p.eval (regularDilation d t x) =
        (dilationRadius t ^ d / (dilationRadius t ^ 2) ^ Module.finrank F X) * (A.term m).integral x := by
      rw [ChartOrbit.eval, ← hσ.integral_comp']
      change _ = _ * ∫ q, orbitFunction H (A.term m).x x q ∂(A.term m).ν
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards with q
      induction q using Quotient.inductionOn with
      | h j =>
        rw [hor]
        change _ * x ((t ^ 2)⁻¹ • (t ^ 2 • (j⁻¹ • (A.term m).x))) = _ * x (j⁻¹ • (A.term m).x)
        rw [inv_smul_smul]
    simp only [hι, Option.elim_some, hk, ht, LinearMap.smul_apply, smul_eq_mul]
    have h : dilationRadius t ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr distribHaarChar_pos.ne')
    rw [hr, pow_add, ← pow_mul (dilationRadius t) 2 d, mul_comm 2 d, pow_mul]
    field_simp

theorem principalRows : PrincipalRowsStatement.{g,h,x,i,r,f,z,k,l,y,a,b} := by
  intro G _ _ _ _ _ _ _ H _ _ _ _ _ _ _ μ _ _ _ ν _ θ ι V δ τ c P u F _ _ _ _ X _ _ _ _ _ _
    e t d I T o κ K _ _ _ _ _ η Z _ _ L _ _ _ _ _ ν₀ Y _ _ _ _ _ _ e' d' rank M π SO
    R S A B B' C hθ hi hf hu hd he ht hT hcomp hr hr' hchart hsupp hrows m
  obtain ⟨W, hW, hrows⟩ := hrows
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hrows
  let q := fun n => ((dilationRadius (t n) ^ 2) ^ rank)⁻¹
  have aux (n : ℕ) (i : I) : ∃ D : Distribution Z, n₀ ≤ n →
      (∀ x z, LieMatches A B x z → D z = ∑ j, κ i j *
        ((o i j).elim 0 fun p => p.eval (regularDilation d (t n) x))) ∧
      (∀ z y, LieMatches B' C z y →
        InChart e' (regularDilation d' (t n) (m • y)) (M n (m • y)) →
        Function.support (M n (m • y)) ⊆ W → SO i (π (M n (m • y))) = m * D z) := by
    by_cases hn : n₀ ≤ n
    · obtain ⟨r, s, a, b, v, hp, hab, hv, hso⟩ := hn₀ n hn i
      refine ⟨q n • (a • (B r).value), fun _ => ⟨?_, ?_⟩⟩
      · intro x z hx
        rw [← presented_sum hr hp x, hx r]
        simp only [LinearMap.smul_apply, smul_eq_mul, q]
      · intro z y hz hy hw
        rw [hso _ hw, (C s).groupValue_eq v hr' hv hy, hab, map_smul]
        simp only [LinearMap.smul_apply, smul_eq_mul, hz s, q]
        ring
    · exact ⟨0, fun h => (hn h).elim⟩
  choose D hD using aux
  refine ⟨fun n i => m • D n i, ?_, ?_⟩
  · intro x z hx
    apply twistedChartTransfer μ ν θ ι V δ τ c P u e t d T o κ D x z hθ hi hf hu hd he ht hT hcomp
    filter_upwards [eventually_ge_atTop n₀] with n hn i
    exact (hD n i hn).1 x z hx
  · intro z y hz
    filter_upwards [eventually_ge_atTop n₀, hchart (m • y), hsupp (m • y) W hW] with n hn hy hw i
    exact (hD n i hn).2 z y hz hy hw

end Langlands.Endoscopy.Generic
