import Langlands.Representation.Hecke.LevelHeckeCornerLinear
import Langlands.Representation.Hecke.LevelHeckeCutoffTrace

/-! # Comparison of level samples with Haar integration -/

noncomputable section

namespace Langlands.Hecke.LevelCorner

open MeasureTheory Measure Langlands.Shimura Langlands.Shimura.LevelHecke Finset Filter

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G))

theorem integral_cosetTest (q : G ⧸ K.toSubgroup) :
    ∫ g, cosetTest μ K hK q g ∂μ = 1 := by
  change (∫ g, (μ.real (K : Set G) : ℂ)⁻¹ *
    (K : Set G).indicator (fun _ => (1 : ℂ)) (q.out⁻¹ * g) ∂μ) = 1
  rw [integral_const_mul, integral_mul_left_eq_self, integral_indicator_const 1 K.isOpen.measurableSet]
  simpa only [Complex.real_smul, smul_eq_mul, mul_one] using
    inv_mul_cancel₀ (HeckeAlgebra.compactOpen_complex_mass_ne_zero μ K hK)

theorem cosetTest_mul_integrable (q : G ⧸ K.toSubgroup) {T : G → ℂ} (hT : Continuous T) :
    Integrable (fun g => cosetTest μ K hK q g * T g) μ := by
  let f := HeckeAlgebra.toTestFunction μ (cosetTest μ K hK q)
  exact (f.continuous.mul hT).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right

variable [μ.IsMulRightInvariant]

theorem integral_cosetTest_mul_eq_sample (q : G ⧸ K.toSubgroup) {T : G → ℂ} (hT : Continuous T)
    (J : Subgroup K.toSubgroup) [Fintype (K.toSubgroup ⧸ J)]
    (hj : ∀ t : K.toSubgroup, ∀ j : J,
      T (q.out * (t : G) * (j.val : G)) = T (q.out * (t : G))) :
    (∫ g, cosetTest μ K hK q g * T g ∂μ) = cosetSample J T q.out := by
  classical
  let f := cosetTest μ K hK q
  have hf (k : K.toSubgroup) (g : G) : f (g * k) = f g := by
    simp only [f, cosetTest_apply, QuotientGroup.mk_mul_of_mem g k.property]
  have he (k : K.toSubgroup) :
      (∫ g, f g * T (g * k) ∂μ) = ∫ g, f g * T g ∂μ := by
    simpa only [hf] using integral_mul_right_eq_self (μ := μ) (fun g => f g * T g) (k : G)
  have hs (g : G) : (∑ x : K.toSubgroup ⧸ J, f g * T (g * (x.out : G))) =
      f g * ∑ x : K.toSubgroup ⧸ J, T (q.out * (x.out : G)) := by
    rw [← mul_sum]
    by_cases hg : (g : G ⧸ K.toSubgroup) = q
    · have hmem := QuotientGroup.eq.mp ((QuotientGroup.out_eq' q).trans hg.symm)
      let k : K.toSubgroup := ⟨q.out⁻¹ * g, hmem⟩
      have hk : g = q.out * (k : G) := (mul_inv_cancel_left _ _).symm
      congr 1
      refine Fintype.sum_equiv (MulAction.toPerm k) _ _ ?_
      intro u
      have hu : MulAction.toPerm k u = (↑(k * u.out) : K.toSubgroup ⧸ J) := by
        change k • u = k • (↑u.out : K.toSubgroup ⧸ J)
        rw [QuotientGroup.out_eq']
      obtain ⟨j, h⟩ := QuotientGroup.mk_out_eq_mul (s := J) (k * u.out)
      rw [hu, h, Subgroup.coe_mul, ← mul_assoc, hj, Subgroup.coe_mul, hk, mul_assoc]
    · simp [f, cosetTest_apply, hg]
  have hi (x : K.toSubgroup ⧸ J) (_ : x ∈ univ) : Integrable (fun g => f g * T (g * (x.out : G))) μ :=
    cosetTest_mul_integrable μ K hK q (hT.comp (continuous_id.mul continuous_const))
  have h := integral_finsetSum _ hi
  simp only [hs, he, sum_const, card_univ, nsmul_eq_mul] at h
  rw [integral_mul_const, show (∫ g, f g ∂μ) = 1 from integral_cosetTest μ K hK q, one_mul] at h
  rw [cosetSample, h, inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Pair a level Hecke element with a scalar function using normalized coset
indicators in the measure-dependent Hecke algebra. -/
def levelPairing (a : LevelHeckeAlgebra ℂ K.toSubgroup) (T : G → ℂ) : ℂ :=
  ∫ g, toCorner μ K hK a g * T g ∂μ

variable {I : Type*} {l : Filter I} {D : I → Subgroup K.toSubgroup}
    [∀ i, Fintype (K.toSubgroup ⧸ D i)]

theorem eventually_levelPairing_eq_sample (hD : ShrinksToOne l D)
    (a : LevelHeckeAlgebra ℂ K.toSubgroup) {T : G → ℂ} (hT : IsLocallyConstant T) :
    ∀ᶠ i in l, levelPairing μ K hK a T = levelSample (D i) a T 1 := by
  have he (g : G) : toCorner μ K hK a g * T g =
      ∑ q ∈ a.val.support, a.val q * (cosetTest μ K hK q g * T g) := by
    change evaluation μ g (expansion μ K hK a.val) * T g = _
    rw [expansion, Finsupp.linearCombination_apply, Finsupp.sum, _root_.map_sum, sum_mul]
    refine sum_congr rfl fun q _ => ?_
    rw [_root_.map_smul, smul_eq_mul, mul_assoc]
    rfl
  have hc : ∀ᶠ i in l, ∀ q ∈ a.val.support, ∀ t : K.toSubgroup, ∀ j : D i,
      T (q.out * (t : G) * (j.val : G)) = T (q.out * (t : G)) := by
    rw [eventually_all_finset]
    intro q _
    filter_upwards [hD.eventually_constant hT (hK.image (continuous_const.mul continuous_id :
      Continuous (fun t : G => q.out * t)))] with i hi
    exact fun t => hi _ ⟨t, t.property, rfl⟩
  filter_upwards [hc] with i hi
  have hint (q : G ⧸ K.toSubgroup) (_ : q ∈ a.val.support) :
      Integrable (fun g => a.val q * (cosetTest μ K hK q g * T g)) μ :=
    (cosetTest_mul_integrable μ K hK q hT.continuous).const_mul _
  unfold levelPairing
  simp_rw [he]
  rw [integral_finsetSum _ hint, levelSample_eq]
  refine sum_congr rfl fun q hq => ?_
  rw [one_mul, integral_const_mul, integral_cosetTest_mul_eq_sample μ K hK q hT.continuous _ (hi q hq)]

end Langlands.Hecke.LevelCorner

namespace Langlands.Shimura.LevelHecke

open MeasureTheory Measure Filter TopologicalSpace Hecke.LevelCorner

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G] (μ : Measure G)
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] {K : CompactOpenLevel G} {d : ℕ}
    {I : Type*} {l : Filter I} [l.NeBot] {D : I → Subgroup K.subgroup}
    [∀ i, Fintype (K.subgroup ⧸ D i)]

theorem MatrixSeparation.integral_eq_zero (h : MatrixSeparation K d)
    [∀ i, (D i).Normal] (hD : ShrinksToOne l D)
    (hi : ∃ B : ℕ, ∀ p > B, p.Prime → ∀ᶠ i in l, ¬p ∣ Fintype.card (K.subgroup ⧸ D i))
    (a : LevelHeckeAlgebra ℂ K.subgroup)
    (ht : ∀ m ≤ d*d, ∀ φ : LevelHeckeAlgebra ℂ K.subgroup →ₐ[ℂ] Matrix (Fin m) (Fin m) ℂ,
      (φ a).trace = 0)
    {T : G → ℤ} (hT : IsLocallyConstant T) (hlift : HasClassPowerLifts T) :
    (∫ g, toCorner μ K.openSubgroup K.isCompact a g * (T g : ℂ) ∂μ) = 0 := by
  have he := eventually_levelPairing_eq_sample μ K.openSubgroup K.isCompact hD a
    (hT.comp (fun z : ℤ => (z : ℂ)))
  obtain ⟨i, hi', hz⟩ := (he.and (h.eventually_cutoff_zero hD hi a ht hT hlift)).exists
  exact hi'.trans hz

end Langlands.Shimura.LevelHecke
