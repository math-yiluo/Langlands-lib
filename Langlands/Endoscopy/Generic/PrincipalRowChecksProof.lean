import Langlands.Endoscopy.Generic.PrincipalRowChecks
import Langlands.Endoscopy.Generic.RowChecksProof

/-! # Constructing intermediate distributions from finite orbital tests -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered Filter

universe g h x i r k l y a b z

private theorem checks_sum {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
    {ν : Measure H} [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
    {X : Type x} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    [MulAction H X] [ContinuousSMul H X] {I J : Type} [Fintype I] [Fintype J]
    {R : I → OrbitRow ν X} {S : J → OrbitRow ν X} {a : I → ℂ} {b : J → ℂ}
    (hc : RowChecks (Sum.elim R S) (Sum.elim a (-b))) (f : SchwartzBruhat X) :
    ∑ i, a i * (R i).value f = ∑ j, b j * (S j).value f := by
  have hz := (rowChecks _ _).1 hc f
  rw [Fintype.sum_sum_type] at hz
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib] at hz
  exact sub_eq_zero.mp (by rwa [sub_eq_add_neg])

/-- The first weighted sum of intermediate orbital integrals works for both
kinds of matches, after multiplying by the common chart scalar. -/
theorem principalRowChecks : PrincipalRowChecksStatement.{g,h,x,i,r,k,l,y,a,b,z} := by
  intro G _ _ _ _ _ θ I T H _ _ _ _ _ _ _ ν _ _ X _ _ _ _ _ _
    K _ _ _ _ _ _ _ η _ _ Z _ _ _ _ _ _ L _ _ _ _ _ _ _ ν₀ _ _ Y _ _ _ _ _ _
    P M π SO s q R D J W A B B' C hP hM href
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 href
  have aux (n : ℕ) (i : I) : ∃ V : Distribution Z, n₀ ≤ n →
      (∀ x v, LieMatches A B x v → (R n i).value x = V v) ∧
      (∀ v y, LieMatches B' C v y → (D n i).value y = V v) := by
    by_cases hn : n₀ ≤ n
    · obtain ⟨m,o,j,w,a,b,hR,hB,hD⟩ := hn₀ n hn i
      refine ⟨∑ t, a t • (B (j t)).value, fun _ => ⟨?_, ?_⟩⟩
      · intro x v hx
        have h := checks_sum hR x
        simp only [Fintype.sum_unique, one_mul, Function.comp_apply] at h
        rw [h, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [hx, LinearMap.smul_apply, smul_eq_mul]
      · intro v y hy
        have h := checks_sum hD y
        have h' := checks_sum hB v
        simp only [Fintype.sum_unique, one_mul, Function.comp_apply] at h
        simp only [Function.comp_apply] at h'
        rw [h, LinearMap.sum_apply]
        simp only [LinearMap.smul_apply, smul_eq_mul]
        rw [h']
        exact Finset.sum_congr rfl fun t _ => congrArg (b t * ·) (hy (w t)).symm
    · exact ⟨0, fun h => (hn h).elim⟩
  choose V hV using aux
  refine ⟨fun n i => (s * q n) • V n i, ?_, ?_⟩
  · intro x v hx
    filter_upwards [eventually_ge_atTop n₀, hP x] with n hn hp i
    rw [← hp i, LinearMap.smul_apply, LinearMap.smul_apply, (hV n i hn).1 x v hx]
  · intro v y hy
    filter_upwards [eventually_ge_atTop n₀, hM (s • y)] with n hn hm i
    rw [hm i, map_smul, (hV n i hn).2 v y hy, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
    ring

end Langlands.Endoscopy.Generic
