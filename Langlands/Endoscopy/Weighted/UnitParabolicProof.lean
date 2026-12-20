import Langlands.Endoscopy.Weighted.UnitParabolic
import Langlands.Endoscopy.Weighted.UnitEvaluationProof

/-! # The normalized constant term of the twisted unit: proof

The three parts of `UnitParabolicStatement`. Iwasawa integration of the unit coset gives the
product of the two compact masses, the modulus is trivial on the Levi coset, and the
normalized constant term of the hyperspecial unit is the unit of the Levi. Specializing the
parabolic descent rows at the unit then gives `WeightedDescent.Descends`.
See `UnitParabolicProof.md`. -/

noncomputable section

open MeasureTheory Langlands.HarmonicAnalysis Langlands.Endoscopy.SimultaneousTransfer
open scoped ENNReal NNReal

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v

section Coset

variable {A : Tests.{u,v}} (R : Ordinary A)

/-- In the chart at the chosen point, `gδ` lies in the hyperspecial coset iff `g ∈ K`. -/
theorem Ordinary.left_point_mem_coset_iff (g : R.G) :
    R.space.left g R.point ∈ R.coset ↔ g ∈ R.measure.K := by
  constructor
  · rintro ⟨k, hk, e⟩
    have hkg : k = g := (R.space.chart R.point).injective e
    exact hkg ▸ hk
  · intro hg
    exact ⟨g, hg, rfl⟩

/-- For any origin `p` in the hyperspecial coset, `gp` lies in the coset iff `g ∈ K`. -/
theorem Ordinary.left_mem_coset_iff_of_origin_mem {p : R.X} (hp : p ∈ R.coset) (g : R.G) :
    R.space.left g p ∈ R.coset ↔ g ∈ R.measure.K := by
  obtain ⟨a, ha, rfl⟩ := hp
  change R.space.left g (R.space.left a R.point) ∈ R.coset ↔ _
  rw [← R.space.mul_left, R.left_point_mem_coset_iff, mul_mem_cancel_right ha]

/-- The twist of the chosen point preserves `K`. -/
theorem Ordinary.ad_point_mem_iff (x : R.G) :
    R.space.ad R.point x ∈ R.measure.K ↔ x ∈ R.measure.K := by
  constructor
  · intro hx
    rw [← R.normalizes] at hx
    obtain ⟨y, hy, e⟩ := Subgroup.mem_map.1 hx
    have hyx : y = x := (R.space.ad R.point).injective e
    exact hyx ▸ hy
  · intro hx
    rw [← R.normalizes]
    exact Subgroup.mem_map.2 ⟨x, hx, rfl⟩

/-- The twist of every point of the hyperspecial coset preserves `K`, since
`ad(aδ) = Int(a) ∘ ad(δ)` with `a ∈ K`. -/
theorem Ordinary.ad_mem_iff {p : R.X} (hp : p ∈ R.coset) (x : R.G) :
    R.space.ad p x ∈ R.measure.K ↔ x ∈ R.measure.K := by
  obtain ⟨a, ha, rfl⟩ := hp
  change R.space.ad (R.space.left a R.point) x ∈ _ ↔ _
  rw [TwistedSpace.ad_left, MulEquiv.trans_apply, MulAut.conj_apply,
    mul_mem_cancel_right (inv_mem ha), mul_mem_cancel_left ha, R.ad_point_mem_iff]

/-- The hyperspecial coset is stable under conjugation by `K`. -/
theorem Ordinary.conj_mem_coset_iff_via_chart {k : R.G} (hk : k ∈ R.measure.K) (p : R.X) :
    R.space.conj k p ∈ R.coset ↔ p ∈ R.coset := by
  obtain ⟨g, rfl⟩ := (R.space.chart R.point).surjective p
  rw [TwistedSpace.conj_chart, TraceFormula.twistedConj_apply]
  change R.space.left _ R.point ∈ R.coset ↔ R.space.left g R.point ∈ R.coset
  rw [R.left_point_mem_coset_iff, R.left_point_mem_coset_iff,
    mul_mem_cancel_right ((R.ad_point_mem_iff k).2 hk), mul_mem_cancel_left (inv_mem hk)]

end Coset

section Chart

variable {A B : Tests.{u,v}} {R : Ordinary A} {T : Ordinary B}
  [TopologicalSpace R.X] [TopologicalSpace T.X] (Q : UnitChart R T)

/-- Membership of `i(m) v` in `K` splits along the Levi and unipotent factors. -/
theorem UnitChart.mul_mem_iff (m : T.G) (v : Q.P.U) :
    Q.P.i m * v.val ∈ R.measure.K ↔ m ∈ T.measure.K ∧ v.val ∈ R.measure.K := by
  constructor
  · intro h
    have hm := Q.projection m v h
    exact ⟨(Q.intersection m).1 hm, (mul_mem_cancel_left hm).1 h⟩
  · rintro ⟨hm, hv⟩
    exact mul_mem ((Q.intersection m).2 hm) hv

/-- The Levi embedding sends the Levi coset into the ambient coset. -/
theorem UnitChart.j_mem_coset {y : T.X} (hy : y ∈ T.coset) : Q.P.j y ∈ R.coset := by
  obtain ⟨m, hm, rfl⟩ := hy
  change Q.P.j (T.space.left m T.point) ∈ R.coset
  rw [Q.P.left, R.left_mem_coset_iff_of_origin_mem Q.origin]
  exact (Q.intersection m).2 hm

/-- `j(y) u` lies in the ambient coset iff `y` lies in the Levi coset and `u ∈ K`. -/
theorem UnitChart.right_mem_coset_iff (y : T.X) (u : Q.P.U) :
    R.space.right (Q.P.j y) u.val ∈ R.coset ↔ y ∈ T.coset ∧ u.val ∈ R.measure.K := by
  obtain ⟨m, rfl⟩ := (T.space.chart T.point).surjective y
  change R.space.right (Q.P.j (T.space.left m T.point)) u.val ∈ R.coset ↔
    T.space.left m T.point ∈ T.coset ∧ _
  rw [Q.P.left, R.space.commute, TwistedSpace.right_eq_left_ad, ← R.space.mul_left,
    R.left_mem_coset_iff_of_origin_mem Q.origin, T.left_point_mem_coset_iff, ← Q.P.restrict,
    Q.mul_mem_iff, Q.P.restrict, R.ad_mem_iff Q.origin]

/-- The membership test for the integrand of the normalized constant term. -/
theorem UnitChart.conj_right_mem_coset_iff (y : T.X) (z : Q.P.U × Q.P.K) :
    R.space.conj z.2.val (R.space.right (Q.P.j y) z.1.val) ∈ R.coset ↔
      y ∈ T.coset ∧ z.1.val ∈ R.measure.K := by
  have hk : z.2.val ∈ R.measure.K := Q.compact ▸ z.2.property
  rw [R.conj_mem_coset_iff_via_chart hk, Q.right_mem_coset_iff]

/-- The Iwasawa preimage of `K` is `K_M × (U ∩ K) × K`. -/
theorem UnitChart.iwasawa_preimage :
    (fun q : T.G × (Q.P.U × Q.P.K) => Q.P.i q.1 * Q.P.uk q.2) ⁻¹' (R.measure.K : Set R.G) =
      (T.measure.K : Set T.G) ×ˢ ((Subtype.val ⁻¹' (R.measure.K : Set R.G)) ×ˢ Set.univ) := by
  ext ⟨m, u, k⟩
  have hk : k.val ∈ R.measure.K := Q.compact ▸ k.property
  simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true, SetLike.mem_coe,
    ParabolicChart.uk]
  rw [← mul_assoc, mul_mem_cancel_right hk, Q.mul_mem_iff]

variable [SecondCountableTopology R.G]

/-- The Iwasawa coordinate map is measurable. -/
theorem UnitChart.measurable_iwasawa :
    Measurable (fun q : T.G × (Q.P.U × Q.P.K) => Q.P.i q.1 * Q.P.uk q.2) := by
  have hi : Measurable (Q.P.i : T.G → R.G) := Q.P.i.continuous.measurable
  have hu : Measurable (fun q : T.G × (Q.P.U × Q.P.K) => (q.2.1 : R.G)) :=
    measurable_subtype_coe.comp (measurable_fst.comp measurable_snd)
  have hk : Measurable (fun q : T.G × (Q.P.U × Q.P.K) => (q.2.2 : R.G)) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
  exact (hi.comp measurable_fst).mul (hu.mul hk)

/-- The product of the two compact masses is one. -/
theorem UnitChart.volume_mul :
    Q.P.du (Subtype.val ⁻¹' (R.measure.K : Set R.G)) * Q.P.dk Set.univ = 1 := by
  have hK : MeasurableSet (R.measure.K : Set R.G) := R.measure.isOpen.measurableSet
  have hμ := R.measure.volume
  rw [Q.iwasawa, Measure.map_apply Q.measurable_iwasawa hK, Q.iwasawa_preimage,
    Measure.prod_prod, Measure.prod_prod, T.measure.volume, one_mul] at hμ
  exact hμ

/-- The relative modulus is trivial on the Levi coset. -/
theorem UnitChart.root_eq_one {y : T.X} (hy : y ∈ T.coset) : Q.P.root y = 1 := by
  set S : Set Q.P.U := Subtype.val ⁻¹' (R.measure.K : Set R.G) with hSdef
  have hS : MeasurableSet S := measurable_subtype_coe R.measure.isOpen.measurableSet
  have hvol : Q.P.du S * Q.P.dk Set.univ = 1 := Q.volume_mul
  have h0 : Q.P.du S ≠ 0 := left_ne_zero_of_mul_eq_one hvol
  have hb : Q.P.dk Set.univ ≠ 0 := right_ne_zero_of_mul_eq_one hvol
  have htop : Q.P.du S ≠ ∞ := by
    intro h
    rw [h, ENNReal.top_mul hb] at hvol
    exact ENNReal.top_ne_one hvol
  have hpre : (Q.P.adU y) ⁻¹' S = S := by
    ext u
    simp only [hSdef, Set.mem_preimage, SetLike.mem_coe]
    rw [Q.P.restrict, R.ad_mem_iff (Q.j_mem_coset hy)]
  have hc : Continuous (R.space.ad (Q.P.j y)) :=
    (R.space.continuousAd Q.P.ambient (Q.P.j y)).continuous
  have hfun : (Q.P.adU y : Q.P.U → Q.P.U) = fun u =>
      ⟨R.space.ad (Q.P.j y) u.val, Q.P.restrict y u ▸ (Q.P.adU y u).property⟩ :=
    funext fun u => Subtype.ext (Q.P.restrict y u)
  have hmeas : Measurable (Q.P.adU y : Q.P.U → Q.P.U) := by
    rw [hfun]
    exact (hc.measurable.comp measurable_subtype_coe).subtype_mk
  have hm := congrArg (fun ν : Measure Q.P.U => ν S) (Q.P.modulus y)
  rw [Measure.map_apply hmeas hS, hpre, Measure.smul_apply, smul_eq_mul] at hm
  have h1 : ((Q.P.root y : ℝ≥0∞) ^ 2)⁻¹ = 1 := (ENNReal.mul_eq_right h0 htop).1 hm.symm
  rw [ENNReal.inv_eq_one, ← ENNReal.coe_pow, ENNReal.coe_eq_one] at h1
  exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).1 h1

end Chart

/-- `ParabolicVolumeStatement`: the product of the compact masses, the trivial modulus and the
membership test. -/
theorem parabolicVolume : ParabolicVolumeStatement.{u,v} := by
  intro A B R T _ _ _ Q
  exact ⟨Q.volume_mul, fun y hy => Q.root_eq_one hy, fun y z => Q.conj_right_mem_coset_iff y z⟩

/-- `ParabolicUnitStatement`: the normalized constant term of the hyperspecial unit is the unit
of the Levi. -/
theorem parabolicUnit : ParabolicUnitStatement.{u,v} := by
  intro A R _ _ _ hR
  obtain ⟨⟨U, hUK, hUo⟩, hU⟩ := unitTest.{u,v} A R hR
  have hpt : U.origin ∈ R.coset := hUo ▸ ⟨1, R.measure.K.one_mem, R.space.one_left R.point⟩
  obtain ⟨htest, hlc, hcs⟩ := hU U hUK hpt
  rw [htest] at hlc hcs
  refine ⟨⟨R.coset.indicator fun _ => 1,
    (⟨hlc, hcs⟩ : IsLocallyConstant _ ∧ HasCompactSupport _)⟩, rfl, ?_⟩
  intro B T _ Q ω hω
  funext y
  simp only [ParabolicChart.constant]
  set S : Set (Q.P.U × Q.P.K) := (Subtype.val ⁻¹' (R.measure.K : Set R.G)) ×ˢ Set.univ
    with hSdef
  by_cases hy : y ∈ T.coset
  · have hint : (fun z : Q.P.U × Q.P.K => (ω z.2.val : ℂ) *
        (⟨R.coset.indicator fun _ => 1,
          (⟨hlc, hcs⟩ : IsLocallyConstant _ ∧ HasCompactSupport _)⟩ : SchwartzBruhat R.X)
          (R.space.conj z.2.val (R.space.right (Q.P.j y) z.1.val))) =
        S.indicator fun _ => (1 : ℂ) := by
      funext z
      have hk : z.2.val ∈ R.measure.K := Q.compact ▸ z.2.property
      rw [hω _ hk, Units.val_one, one_mul]
      change R.coset.indicator (fun _ => (1 : ℂ)) _ = _
      by_cases hz : z.1.val ∈ R.measure.K
      · rw [Set.indicator_of_mem ((Q.conj_right_mem_coset_iff y z).2 ⟨hy, hz⟩),
          Set.indicator_of_mem (show z ∈ S from ⟨hz, Set.mem_univ _⟩)]
      · rw [Set.indicator_of_notMem (fun h => hz ((Q.conj_right_mem_coset_iff y z).1 h).2),
          Set.indicator_of_notMem (show z ∉ S from fun h => hz h.1)]
    have hS : MeasurableSet S :=
      (measurable_subtype_coe R.measure.isOpen.measurableSet).prod MeasurableSet.univ
    rw [hint, integral_indicator_const _ hS, Measure.real, hSdef, Measure.prod_prod,
      Q.volume_mul, Q.root_eq_one hy, Set.indicator_of_mem hy]
    simp
  · have hint : (fun z : Q.P.U × Q.P.K => (ω z.2.val : ℂ) *
        (⟨R.coset.indicator fun _ => 1,
          (⟨hlc, hcs⟩ : IsLocallyConstant _ ∧ HasCompactSupport _)⟩ : SchwartzBruhat R.X)
          (R.space.conj z.2.val (R.space.right (Q.P.j y) z.1.val))) = fun _ => 0 := by
      funext z
      change _ * R.coset.indicator (fun _ => (1 : ℂ)) _ = 0
      rw [Set.indicator_of_notMem (fun h => hy ((Q.conj_right_mem_coset_iff y z).1 h).1),
        mul_zero]
    rw [hint, integral_zero, mul_zero, Set.indicator_of_notMem hy]

/-- `UnitDescentStatement`: the parabolic rows at the unit give weighted descent on the span of
the generators. -/
theorem unitDescent : UnitDescentStatement.{u,v} := by
  intro I _ S A D hD γ hγ h l
  obtain ⟨_, _, _, hT, hR, Q, ω, hω, hrow⟩ := hD h l
  obtain ⟨f, hf, hQ⟩ := parabolicUnit.{u,v} _ (D.inducedForm h l) hR
  have key : ∀ γ' ∈ D.generators,
      (D.inducedForm h l).r (D.induce (D.diagram.larger h l) γ') =
        ∑ j : D.diagram.Partner h l, (D.diagram.d h l j : ℂ) *
          (D.form (D.diagram.partner h l j)).r γ' := by
    intro γ' hγ'
    calc (D.inducedForm h l).r (D.induce (D.diagram.larger h l) γ')
        = (D.inducedForm h l).J (D.inducedForm h l).measure.μ f.val
            (D.induce (D.diagram.larger h l) γ') := by rw [hf]; rfl
      _ = ∑ j : D.diagram.Partner h l, (D.diagram.d h l j : ℂ) *
            (D.form (D.diagram.partner h l j)).J (D.form (D.diagram.partner h l j)).measure.μ
              ((Q j).P.constant ω f) γ' := hrow γ' hγ' f
      _ = _ := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [@hQ _ _ (hT j) (Q j) ω hω]
        rfl
  let L : Module.Dual ℂ A.Q →ₗ[ℂ] ℂ := (D.inducedForm h l).r ∘ₗ D.induce (D.diagram.larger h l)
  let M : Module.Dual ℂ A.Q →ₗ[ℂ] ℂ := ∑ j : D.diagram.Partner h l,
    (D.diagram.d h l j : ℂ) • (D.form (D.diagram.partner h l j)).r
  have hLM : Set.EqOn L M D.generators := fun γ' hγ' => by
    simp only [L, M, LinearMap.comp_apply, LinearMap.sum_apply,
      LinearMap.smul_apply, smul_eq_mul]
    exact key γ' hγ'
  have := LinearMap.eqOn_span hLM hγ
  simpa only [L, M, LinearMap.comp_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul] using this

/-- `UnitParabolicStatement`. -/
theorem unitParabolic : UnitParabolicStatement.{u,v} :=
  ⟨parabolicVolume, parabolicUnit, unitDescent⟩

end Langlands.Endoscopy.Weighted.Unramified
