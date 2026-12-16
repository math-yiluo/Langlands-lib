import Langlands.Covering.KazhdanPatterson.KPAffineEllipticTest

/-! # Affine elliptic supercusp tests on tame covers -/

noncomputable section
namespace Langlands.KazhdanPatterson
open AffineGeneric GeneralLinear LevelZero ValuativeRel MeasureTheory HarmonicAnalysis
  JacquetLanglands BaseChange TraceFormula QuotientIntegration
open NormalizedTwoCocycle.Extension (projection sectionMap)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace

/-- Each term of a finite sum can be eliminated using a left translation acting
by scalars on all terms. Only the whole sum has to be integrable in the
nontrivial case. -/
private theorem integral_eigen_sum {G ι : Type*} [Group G] [MeasurableSpace G]
    [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
    (f : ι → G → ℂ) (s : Finset ι) (c : ι → ℂ)
    (h : ∀ i ∈ s, c i ≠ 0 → ∃ z : G, ∃ a : ι → ℂ, a i ≠ 1 ∧
      ∀ j u, f j (z * u) = a j * f j u) :
    ∫ u, (∑ i ∈ s, c i * f i u) ∂μ = 0 := by
  classical
  induction s using Finset.induction_on generalizing c with
  | empty => simp
  | @insert i s hi ih =>
    by_cases hci : c i = 0
    · simp only [Finset.sum_insert hi, hci, zero_mul, zero_add]
      exact ih c fun j hj => h j (Finset.mem_insert_of_mem hj)
    obtain ⟨z, a, hai, he⟩ := h i (Finset.mem_insert_self i s) hci
    let g (u : G) := ∑ j ∈ insert i s, c j * f j u
    have hk : (fun u => g (z * u) - a i * g u) =
        fun u => ∑ j ∈ s, ((a j - a i) * c j) * f j u := by
      funext u
      simp only [g, he]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_insert hi]
      rw [show c i * (a i * f i u) - a i * (c i * f i u) = 0 by ring, zero_add]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h0 : ∫ u, g (z * u) - a i * g u ∂μ = 0 := by
      rw [hk]
      apply ih
      exact fun j hj hn => h j (Finset.mem_insert_of_mem hj) (right_ne_zero_of_mul hn)
    change ∫ u, g u ∂μ = 0
    by_contra hn
    have hg : Integrable g μ := Classical.byContradiction fun hng => hn (integral_undef hng)
    have hz : Integrable (fun u => g (z * u)) μ := by
      by_contra he'
      exact hn ((integral_mul_left_eq_self g z).symm.trans (integral_undef he'))
    rw [integral_sub hz (hg.const_mul _), integral_mul_left_eq_self, integral_const_mul] at h0
    exact hai (mul_right_cancel₀ hn (by rw [one_mul]; exact (sub_eq_zero.mp h0).symm))

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ} {A : Type*} [CommGroup A]
  {σ : CentralTwoCocycle (GeneralLinear (m+1) F) A}
  [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]

/-- Pull a test back to a compact open subgroup of the cover and extend by zero. -/
def kpAffinePullback (S : Subgroup σ.Extension) (ho : IsOpen (S : Set σ.Extension))
    (hc : IsCompact (S : Set σ.Extension)) (hp : Continuous (projection σ))
    (f : SchwartzBruhat (GeneralLinear (m+1) F)) : SchwartzBruhat σ.Extension := by
  refine ⟨(S : Set σ.Extension).indicator (fun x => f (projection σ x)), ?_,
    HasCompactSupport.intro' hc (Subgroup.isClosed_of_isOpen _ ho)
      (fun x hx => Set.indicator_of_notMem hx _)⟩
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  by_cases hx : x ∈ S
  · have hf := ((IsLocallyConstant.iff_eventually_eq ⇑f).mp f.property.1) (projection σ x)
    filter_upwards [ho.mem_nhds hx, hp.continuousAt.eventually hf] with y hy h
    rw [Set.indicator_of_mem hy, Set.indicator_of_mem hx]
    exact h
  · filter_upwards [(Subgroup.isClosed_of_isOpen _ ho).isOpen_compl.mem_nhds hx] with y hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem affineForm_pow (ϖ : Fˣ) (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    (r : Fin (m+1) → Residue F) {g : GeneralLinear (m+1) F} (hg : g ∈ iwahoriRadical m) (k : ℕ) :
    affineForm ϖ r (g ^ k) = (k : Residue F) * affineForm ϖ r g := by
  induction k with
  | zero => simp [affineForm, groupCoord_one]
  | succ k ih => rw [pow_succ, affineForm_mul hϖ r (pow_mem hg k) hg, ih, Nat.cast_succ,
      add_mul, one_mul]

variable {S : Subgroup σ.Extension} {ho : IsOpen (S : Set σ.Extension)}
  {hc : IsCompact (S : Set σ.Extension)} {hp : Continuous (projection σ)}
  {ϖ : Fˣ} {ψ : AddChar (Residue F) ℂ} {χ : MulChar (Residue F) ℂ}

namespace kpAffinePullback

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
@[simp] theorem of_mem {x : σ.Extension} (hx : x ∈ S)
    (f : SchwartzBruhat (GeneralLinear (m+1) F)) :
    kpAffinePullback S ho hc hp f x = f (projection σ x) := Set.indicator_of_mem hx (fun y => f (projection σ y))

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
@[simp] theorem of_notMem {x : σ.Extension} (hx : x ∉ S)
    (f : SchwartzBruhat (GeneralLinear (m+1) F)) :
    kpAffinePullback S ho hc hp f x = 0 := Set.indicator_of_notMem hx (fun y => f (projection σ y))

private theorem translate (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    (hs : S.map (projection σ) = iwahoriRadical m) {z : σ.Extension} (hz : z ∈ S)
    (r : Fin (m+1) → Residue F) (g : σ.Extension) :
    kpAffinePullback S ho hc hp (affineGenericTest ϖ ψ r) (z * g) =
      ψ (affineForm ϖ r (projection σ z)) * kpAffinePullback S ho hc hp (affineGenericTest ϖ ψ r) g := by
  by_cases hg : g ∈ S
  · have hzp : projection σ z ∈ iwahoriRadical m := hs ▸ Subgroup.mem_map_of_mem _ hz
    rw [of_mem (mul_mem hz hg), of_mem hg, map_mul, affineGenericTest_apply, affineGenericTest_apply,
      testFunction_mul_left ψ r hϖ hzp]
  · have hm : z * g ∉ S := fun h => hg (by simpa using S.mul_mem (S.inv_mem hz) h)
    rw [of_notMem hm, of_notMem hg, mul_zero]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension] in
private theorem exists_translate (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    (hA : ∀ a : A, a ^ n = 1) (hn : (n : Residue F) ≠ 0)
    (hs : S.map (projection σ) = iwahoriRadical m)
    (B : BlockShape (m+1)) (hB : 1 < B.length) (N : Subgroup σ.Extension)
    (hN : N.map (projection σ) = B.unipotentSubgroup F) (x : σ.Extension)
    (r : Fin (m+1) → Residue F) (hr : ∀ i, r i ≠ 0) (t : Residue F) :
    ∃ z : N, x * z.val * x⁻¹ ∈ S ∧ affineForm ϖ r (projection σ (x * z.val * x⁻¹)) = t := by
  obtain ⟨u, hu, hu', he⟩ := exists_unipotent_affineForm_eq hϖ r hr (t / (n : Residue F))
    (projection σ x) B hB
  rw [← hN] at hu
  obtain ⟨v,hv,rfl⟩ := hu
  have hq : projection σ (x * v * x⁻¹) ∈ iwahoriRadical m := by
    rw [map_mul, map_mul, map_inv]; exact hu'
  refine ⟨⟨v ^ n, pow_mem hv n⟩, ?_, ?_⟩
  · rw [← hs] at hq
    obtain ⟨w, hw, hw'⟩ := hq
    change x * v ^ n * x⁻¹ ∈ S
    rw [← conj_pow, pow_eq_kpNthPowerLift σ hA, ← hw', ← pow_eq_kpNthPowerLift σ hA]
    exact pow_mem hw n
  · change affineForm ϖ r (projection σ (x * v ^ n * x⁻¹)) = t
    rw [← conj_pow, map_pow, affineForm_pow ϖ hϖ r hq, map_mul, map_mul, map_inv, he,
      mul_div_cancel₀ _ hn]

variable [Fintype (Residue F)]

private theorem formula (x : σ.Extension) :
    kpAffinePullback S ho hc hp (kpAffineEllipticTest m ϖ ψ χ) x =
      (gaussSum χ ψ ^ (m+1))⁻¹ * ∑ r : Fin (m+1) → Residue F,
        (∏ i, χ (r i)) * kpAffinePullback S ho hc hp (affineGenericTest ϖ ψ r) x := by
  by_cases hx : x ∈ S
  · simp only [of_mem hx, kpAffineEllipticTest, Submodule.coe_smul, Submodule.coe_sum,
      Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  · simp only [of_notMem hx, mul_zero, Finset.sum_const_zero]

set_option maxHeartbeats 800000 in
theorem cusp [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
    (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hψ : ψ ≠ 1)
    (hA : ∀ a : A, a ^ n = 1) (hn : (n : Residue F) ≠ 0)
    (hs : S.map (projection σ) = iwahoriRadical m) :
    IsCoverSupercuspForm σ (kpAffinePullback S ho hc hp (kpAffineEllipticTest m ϖ ψ χ)) := by
  classical
  intro B hB N hN _ μ hμ x y
  simp only [formula, integral_const_mul]
  apply mul_eq_zero_of_right
  apply integral_eigen_sum μ (fun r (u : N) => kpAffinePullback S ho hc hp
    (affineGenericTest ϖ ψ r) (x * u.val * y)) Finset.univ (fun r => ∏ i, χ (r i))
  intro r _ hr
  have hnr : ∀ i, r i ≠ 0 := fun i hi => hr (Finset.prod_eq_zero (Finset.mem_univ i)
    (by rw [hi, MulChar.map_zero]))
  obtain ⟨t, ht⟩ : ∃ t, ψ t ≠ 1 := by
    by_contra h
    push Not at h
    exact hψ (DFunLike.ext _ _ fun s => by rw [h s, AddChar.one_apply])
  obtain ⟨z, hz, he⟩ := exists_translate hϖ hA hn hs B hB N hN x r hnr t
  refine ⟨z, fun j => ψ (affineForm ϖ j (projection σ (x * z.val * x⁻¹))),
    by simp only [he]; exact ht, fun j u => ?_⟩
  have hu : x * (z * u : N).val * y = (x * z.val * x⁻¹) * (x * u.val * y) := by
    simp only [Subgroup.coe_mul]; group
  rw [hu, translate hϖ hs hz]

theorem support [CharZero F] (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    (hψ : ψ ≠ 1) (hχ : χ ≠ 1) {x : σ.Extension}
    (hx : kpAffinePullback S ho hc hp (kpAffineEllipticTest m ϖ ψ χ) x ≠ 0) :
    x ∈ S ∧ IsRegularElliptic (projection σ x) := by
  have h : x ∈ S := Classical.byContradiction fun hn => hx (of_notMem hn _)
  rw [of_mem h] at hx
  exact ⟨h, (kpAffineEllipticTest.support hϖ hψ hχ hx).2.1⟩

theorem vanishing [CharZero F] (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
    (hψ : ψ ≠ 1) (hχ : χ ≠ 1) :
    HasVanishingNonEllipticCoverOrbitalIntegrals σ
      (kpAffinePullback S ho hc hp (kpAffineEllipticTest m ϖ ψ χ)) := by
  intro x _ hx _ ν _ _
  rw [coverOrbitalIntegral]
  apply integral_eq_zero_of_ae
  filter_upwards with q
  by_contra hn
  have he := (support hϖ hψ hχ hn).2
  rw [map_mul, map_mul, map_inv, BaseChange.isRegularElliptic_conj_iff] at he
  exact hx he

end kpAffinePullback

/-- The affine test restricted to a compact open subgroup projecting onto the
Iwahori radical is an elliptically supported cover supercusp form in the tame case. -/
def KPAffineCoverTestStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Fintype (Residue F)] (m n : ℕ) (A : Type*) [CommGroup A]
    (σ : CentralTwoCocycle (GeneralLinear (m+1) F) A)
    [TopologicalSpace σ.Extension] [IsTopologicalGroup σ.Extension]
    [MeasurableSpace σ.Extension] [BorelSpace σ.Extension]
    (S : Subgroup σ.Extension) (ho : IsOpen (S : Set σ.Extension))
    (hc : IsCompact (S : Set σ.Extension)) (hp : Continuous (projection σ))
    (ϖ : Fˣ) (ψ : AddChar (Residue F) ℂ) (χ : MulChar (Residue F) ℂ),
    Iwasawa.IsUniformizingElement (valuation F) ϖ → ψ ≠ 1 → χ ≠ 1 →
    (∀ a : A, a ^ n = 1) → (n : Residue F) ≠ 0 → S.map (projection σ) = iwahoriRadical m →
    let f := kpAffinePullback S ho hc hp (kpAffineEllipticTest m ϖ ψ χ)
    (∃ g, f g = 1) ∧ IsCoverSupercuspForm σ f ∧ HasVanishingNonEllipticCoverOrbitalIntegrals σ f ∧
      ∀ g, f g ≠ 0 → g ∈ S ∧ IsRegularElliptic (projection σ g)

theorem kpAffineCoverTest : KPAffineCoverTestStatement := by
  intro F _ _ _ _ _ _ m n A _ σ _ _ _ _ S ho hc hp ϖ ψ χ hϖ hψ hχ hA hn hs
  refine ⟨?_, kpAffinePullback.cusp hϖ hψ hA hn hs, kpAffinePullback.vanishing hϖ hψ hχ,
    fun _ => kpAffinePullback.support hϖ hψ hχ⟩
  obtain ⟨g,hg,hd⟩ := selectionSet_nonempty (m := m) hϖ 1
  rw [← hs] at hg
  obtain ⟨x,hx,rfl⟩ := hg
  refine ⟨x, ?_⟩
  have hpx : projection σ x ∈ iwahoriRadical m := hs ▸ Subgroup.mem_map_of_mem _ hx
  rw [kpAffinePullback.of_mem hx, kpAffineEllipticTest.value hψ hχ hpx, hd, map_one]

end Langlands.KazhdanPatterson
