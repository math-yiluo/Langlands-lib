import Langlands.Endoscopy.GenericIntertwining.GalleryRestriction

/-! # Comparing full and one-parameter normalized values -/

noncomputable section
open Filter Topology
namespace Langlands.Endoscopy.GenericIntertwining.SameLeviFamily

variable {G : Type*} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {K M : Subgroup G} {P Q : LeviParabolic M} {S : Set (LeviParabolic M)}
    {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℂ Λ]
    {π : Λ → Representation ℂ M V} {γ : ℂ → Λ} {J T : ∀ s, SameLeviFamily M (π s)}
    {r : Λ → LeviParabolic M → LeviParabolic M → ℂ}

/-- A scalar test on the common space of compact restrictions. -/
def entryTest (J : ∀ s, SameLeviFamily M (π s)) (P Q : LeviParabolic M)
    (f : ∀ s, P.toParabolic.sections (π s)) (l : Module.Dual ℂ (K → V)) (s : Λ) : ℂ :=
  l (Q.toParabolic.restrictTo K (π s) (J s P Q (f s)))

omit [NormedSpace ℂ Λ] in
private theorem flat_sum {n : ℕ} {g : Fin n → ∀ s, Q.toParabolic.sections (π s)}
    (hg : ∀ i, Q.Flat K π (g i)) (l : Module.Dual ℂ (K → V)) (a : Fin n → Λ → ℂ) (s : Λ) :
    l (Q.toParabolic.restrictTo K (π s) (∑ i, a i s • g i s)) =
      ∑ i, a i s * l (Q.toParabolic.restrictTo K (π 0) (g i 0)) := by
  rw [map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  have he : Q.toParabolic.restrictTo K (π s) (g i s) = Q.toParabolic.restrictTo K (π 0) (g i 0) :=
    funext fun k => hg i s 0 _ k.property
  rw [map_smul, map_smul, smul_eq_mul, he]

theorem HolomorphicAt.analytic_entryTest {s₀ : Λ} (h : HolomorphicAt K S π T s₀)
    (hp : P ∈ S) (hq : Q ∈ S) {f : ∀ s, P.toParabolic.sections (π s)}
    (hf : P.Flat K π f) (l : Module.Dual ℂ (K → V)) :
    AnalyticAt ℂ (entryTest T P Q f l) s₀ := by
  obtain ⟨n, a, g, ha, hg, he⟩ := h P hp Q hq f hf
  have hu : AnalyticAt ℂ (fun s => ∑ i, a i s * l (Q.toParabolic.restrictTo K (π 0) (g i 0))) s₀ :=
    Finset.analyticAt_fun_sum _ fun i _ => (ha i).mul analyticAt_const
  apply hu.congr
  filter_upwards [he] with s hs
  rw [entryTest, hs, flat_sum hg]

/-- At regular punctured parameters the *ambient* test is continuous. -/
theorem CurveEntries.continuous_entryTest (c : CurveEntries K S π γ J)
    (hp : P ∈ S) (hq : Q ∈ S) {f : ∀ s, P.toParabolic.sections (π s)}
    (hf : P.Flat K π f) (l : Module.Dual ℂ (K → V)) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt (entryTest J P Q f l) (γ z) := by
  obtain ⟨d, hd, h₀, he⟩ := c.entries P hp Q hq
  obtain ⟨n, a, g, ha, hg, hA⟩ := he f hf
  filter_upwards [h₀] with z hz
  have hu : AnalyticAt ℂ (fun s => ∑ i, a i s * l (Q.toParabolic.restrictTo K (π 0) (g i 0))) (γ z) :=
    Finset.analyticAt_fun_sum _ fun i _ => (ha i _ trivial).mul analyticAt_const
  apply (hu.div (hd _ trivial) hz).continuousAt.congr
  filter_upwards [(hd _ trivial).continuousAt.eventually_ne hz] with s hs
  apply (div_eq_iff hs).mpr
  dsimp only
  rw [← flat_sum hg l a s, ← hA s hs, map_smul, map_smul, smul_eq_mul, mul_comm, entryTest]

omit [NormedAddCommGroup Λ] [NormedSpace ℂ Λ] in
private theorem entryTest_eq {s : Λ} (h : T s P Q = (r s P Q)⁻¹ • J s P Q)
    (f : ∀ s, P.toParabolic.sections (π s)) (l : Module.Dual ℂ (K → V)) :
    entryTest T P Q f l s = (r s P Q)⁻¹ * entryTest J P Q f l s := by
  rw [entryTest, h, entryTest]
  change l (Q.toParabolic.restrictTo K (π s) ((r s P Q)⁻¹ • J s P Q (f s))) = _
  rw [map_smul, map_smul, smul_eq_mul]

/-- The dense open set for the ambient value need not intersect the curve.
Continuity at regular punctured parameters recovers the tested scaling there. -/
theorem IsNormalizedValue.eq_along {B C : SameLeviFamily M (π (γ 0))}
    (hB : IsNormalizedValue K S π J r (γ 0) B)
    (hC : IsNormalizedValue K S (π ∘ γ) (fun z => J (γ z)) (r ∘ γ) 0 C)
    (c : CurveEntries K S π γ J) (hp : P ∈ S) (hq : Q ∈ S)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ContinuousAt (fun s => (r s P Q)⁻¹) (γ z)) :
    B P Q = C P Q := by
  obtain ⟨T, hT, hB₀, U, hu, O, _, _, hO, hT'⟩ := hB
  obtain ⟨A, hA, hC₀, U', hu', O', ho', _, hO', hA'⟩ := hC
  rw [← hB₀ P hp Q hq, ← hC₀ P hp Q hq]
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro v
  obtain ⟨f, hf, rfl⟩ := c.extensions P hp (γ 0) v
  apply Q.toParabolic.restrictTo_injective K (c.iwasawa Q hq)
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  rw [map_sub, sub_eq_zero]
  let g : ∀ z, P.toParabolic.sections ((π ∘ γ) z) := fun z => f (γ z)
  have hg : P.Flat K (π ∘ γ) g := fun z t => hf (γ z) (γ t)
  have ha := hA.analytic_entryTest hp hq hg l
  have ht := hT.analytic_entryTest hp hq hf l
  have hc := (c.analytic 0 trivial).continuousAt
  have hγ : Tendsto γ (𝓝[≠] (0 : ℂ)) (𝓝 (γ 0)) := hc.continuousWithinAt
  have hsc : ∀ᶠ z in 𝓝[≠] (0 : ℂ), entryTest T P Q f l (γ z) =
      (r (γ z) P Q)⁻¹ * entryTest J P Q f l (γ z) := by
    filter_upwards [hγ.eventually ht.eventually_continuousAt, hγ hu,
      hr, c.continuous_entryTest hp hq hf l] with z hz hU h₁ h₂
    refine tendsto_nhds_unique_of_frequently_eq hz (h₁.mul h₂) ?_
    exact (mem_closure_iff_frequently.mp (hO hU)).mono fun s hs =>
      entryTest_eq (T := T) (J := J) (r := r) (hT' s hs P hp Q hq) f l
  refine tendsto_nhds_unique_of_frequently_eq (ht.continuousAt.tendsto.comp hγ)
    (ha.continuousAt.continuousWithinAt (s := {(0 : ℂ)}ᶜ)) ?_
  refine ((RationalWeyl.frequent_open hu' ho' hO').and_eventually hsc).mono ?_
  rintro z ⟨hz, he⟩
  exact he.trans (entryTest_eq (T := A) (J := fun z => J (γ z)) (r := r ∘ γ)
    (hA' z hz P hp Q hq) g l).symm

end Langlands.Endoscopy.GenericIntertwining.SameLeviFamily
