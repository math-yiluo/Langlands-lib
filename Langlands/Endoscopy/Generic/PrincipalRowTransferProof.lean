import Langlands.Endoscopy.Generic.PrincipalRowTransfer
import Langlands.Endoscopy.Generic.PrincipalAdjointProof

/-! # Principal comparison through weighted sums of Lie equations -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory HarmonicAnalysis Tempered Filter ActionOrbital QuotientIntegration

universe g h x i r k l y a b

section
variable {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H}
    {X : Type x} [TopologicalSpace X] [MulAction H X]

private theorem equal_integrals (A B : OrbitTerm ν X) (h : H) (hx : A.x = h⁻¹ • B.x)
    (ht : OrbitTransport A B (ContinuousMulEquiv.refl H) h) (φ : SchwartzBruhat X) :
    A.integral φ = B.integral φ := by
  let := A.space
  let := A.borel
  let := B.space
  let := B.borel
  obtain ⟨e, he, hmk⟩ := ht.measure
  change (∫ q, orbitFunction H A.x φ q ∂A.ν) = ∫ q, orbitFunction H B.x φ q ∂B.ν
  rw [← he.integral_comp e.toMeasurableEquiv.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with q
  induction q using Quotient.inductionOn with
  | h j =>
    rw [hmk]
    change φ (j⁻¹ • A.x) = φ ((h * j)⁻¹ • B.x)
    rw [hx, mul_inv_rev, mul_smul]

/-- A refined row evaluates to the weighted sum of the refining rows. -/
theorem RefinesRow.value {m : ℕ} {A : Fin m → OrbitRow ν X} {a : Fin m → ℂ} {R : OrbitRow ν X}
    (h : RefinesRow A a R) (φ : SchwartzBruhat X) :
    R.value φ = ∑ j, a j * (A j).value φ := by
  obtain ⟨p,hp,hw⟩ := h
  simp only [OrbitRow.value, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  rw [← Fintype.sum_sigma', ← Fintype.sum_fiberwise p]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hw, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  obtain ⟨⟨j,m⟩, rfl⟩ := u
  obtain ⟨h,hx,ht⟩ := hp j m
  dsimp only
  rw [equal_integrals _ _ h hx ht, mul_assoc]

end

private theorem transport_id {K : Type k} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [LocallyCompactSpace K] [MeasurableSpace K] [BorelSpace K] {η : Measure K}
    {Z : Type} [TopologicalSpace Z] [MulAction K Z] {A B : OrbitRow η Z} {z : ℂ}
    (ht : RowTransport A B (ContinuousMulEquiv.refl K) id z) (v : SchwartzBruhat Z) :
    A.value v = z * B.value v := by
  obtain ⟨σ,hσ⟩ := ht
  simp only [OrbitRow.value, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_equiv σ _ _ fun j => ?_
  obtain ⟨hw,h,hx,htr⟩ := hσ j
  rw [hw, equal_integrals _ _ h hx htr, mul_assoc]

/-- Proof of `PrincipalRowTransferStatement`. -/
theorem principalRowTransfer : PrincipalRowTransferStatement.{g,h,x,i,r,k,l,y,a,b} := by
  intro G _ _ _ _ _ θ I T H _ _ _ _ _ _ ν X _ _ K _ _ _ _ _ _ η Z _ _ L _ _ _ _ _ _ ν₀ Y _ _
    P M π SO s q R D J W A B B' C hP hM href
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 href
  have aux (n : ℕ) (i : I) : ∃ V : Distribution Z, n₀ ≤ n →
      (∀ x v, LieMatches A B x v → (R n i).value x = V v) ∧
      (∀ v y, LieMatches B' C v y → (D n i).value y = V v) := by
    by_cases hn : n₀ ≤ n
    · obtain ⟨m,j,w,a,z,hR,hB,hD⟩ := hn₀ n hn i
      refine ⟨∑ t, a t • (B (j t)).value, fun _ => ⟨?_, ?_⟩⟩
      · intro x v hx
        simp only [hR.value, Function.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply,
          smul_eq_mul]
        exact Finset.sum_congr rfl fun t _ => congrArg (a t * ·) (hx (j t))
      · intro v y hy
        rw [hD.value, LinearMap.sum_apply]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Function.comp_apply, LinearMap.smul_apply, smul_eq_mul, transport_id (hB t), hy, mul_assoc]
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
