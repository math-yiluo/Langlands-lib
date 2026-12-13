import Langlands.BaseChange.Unitary.SimilitudePrincipalSeriesSatake
import Langlands.BaseChange.Unitary.PrincipalSeriesMatrixModulus
import Langlands.BaseChange.Unitary.PrincipalSeriesLeviRestriction
import Langlands.BaseChange.Unitary.SimilitudeOrbitalDescent.IwasawaMeasure
import Langlands.BaseChange.Unitary.SimilitudeChartProductSatake
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.InducedConstantTermFourier
import Langlands.Representation.Hecke.IntegratedConvolution

/-! # The Satake integral from the action on a spherical vector -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open MeasureTheory HarmonicAnalysis
open scoped NNReal

attribute [local instance high] borelMeasurableSpace
attribute [local instance] borelSpace

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
  [T2Space S] {n : ℕ} [NeZero n] (C : SimilitudeModel S n)

private theorem torus_mul_radical_mem_K_iff (h2 : IsUnit (2 : S)) (m : C.T) (u : C.N) :
    m.val * u.val ∈ C.K.subgroup ↔ m.val ∈ C.K.subgroup ∧ u.val ∈ C.K.subgroup := by
  refine ⟨fun h => ?_, fun h => mul_mem h.1 h.2⟩
  let T := C.principalSeriesBorel.borel
  let p := T.sectionM m * T.sectionU u
  have hp := (C.principalSeriesBorel_isIwasawa h2).projection_mem p h
  have he : T.projection p = m := by
    exact (map_mul T.projection (T.sectionM m) (T.sectionU u)).trans
      ((congrArg₂ (· * ·) (T.projection_sectionM m) (T.projection_sectionU u)).trans (mul_one _))
  change (T.projection p).val ∈ C.K.subgroup at hp
  rw [he] at hp
  exact ⟨hp, by simpa only [inv_mul_cancel_left] using C.K.subgroup.mul_mem (inv_mem hp) h⟩

/-- The normalized Iwasawa formula for a right hyperspecial invariant integrable function. -/
theorem integral_eq_torus_radical (h2 : IsUnit (2 : S)) {F : C.G → ℂ}
    (hF : Integrable F C.normalizedHaar) (hK : ∀ k : C.K.subgroup, ∀ g, F (g * k.val) = F g) :
    ∫ g, F g ∂C.normalizedHaar = ∫ m : C.T, ∫ u : C.N, F (m.val * u.val)
      ∂C.radicalHaar ∂C.torusHaar := by
  let := C.secondCountableTopology_G
  let := C.sigmaFinite_torusHaar
  let := C.sigmaFinite_radicalHaar
  have : C.torusHaar.IsMulLeftInvariant := by unfold torusHaar; infer_instance
  have : C.radicalHaar.IsMulLeftInvariant := by unfold radicalHaar; infer_instance
  have hfac (g : C.G) : ∃ m : C.T, ∃ u : C.N, ∃ k ∈ C.K.subgroup, g = m.val * u.val * k := by
    obtain ⟨k, hk, hgk⟩ := C.exists_mul_mem_B g
    obtain ⟨m, u, he⟩ := (C.mem_B_iff _).mp hgk
    exact ⟨m, u, k⁻¹, inv_mem hk, by rw [he, mul_inv_cancel_right]⟩
  have hM : C.torusHaar {m | m.val ∈ C.K.subgroup} = 1 := C.torusHaar_level
  have hU : C.radicalHaar {u | u.val ∈ C.K.subgroup} = 1 := C.radicalHaar_level
  have hκ : C.compactHaar.map Subtype.val = C.normalizedHaar.restrict (C.K.subgroup : Set C.G) :=
    map_comap_subtype_coe C.measurableSet_K _
  have hn : C.T ≤ Subgroup.normalizer (C.N : Set C.G) := C.principalSeriesBorel.borel.normalizes
  rw [HarishChandraSchwartz.integral_eq_integral_compact_levi_unipotent hn C.measurableSet_K
    hfac (C.torus_mul_radical_mem_K_iff h2) hM hU hκ hF]
  simp only [hK, integral_const, probReal_univ, one_smul]

private theorem eval_torus_radical (χ : C.principalSeriesBorel.UnramifiedCharacter)
    (v : C.principalSeriesBorel.principalSeries χ) (m : C.T) (u : C.N) :
    C.principalSeriesBorel.eval χ v (m.val * u.val) =
      (Real.sqrt (C.borelModulus m) : ℂ) * (χ.toMonoidHom m : ℂ) *
        C.principalSeriesBorel.eval χ v 1 := by
  let B := C.principalSeriesBorel
  have h := B.eval_mul_covariant χ v (B.borel.conjugate m u) m 1
  have hδ : (B.borel.halfModulus m : ℂ) = (Real.sqrt (C.borelModulus m) : ℂ) := by
    refine (B.borel.halfModulus_apply m).trans ?_
    rw [Real.coe_sqrt]
    exact congrArg (fun x : ℝ≥0 => (Real.sqrt x : ℂ)) (C.principalSeriesBorel_modulus m)
  have he : (B.borel.conjugate m u).val * m.val = m.val * u.val :=
    inv_mul_cancel_right (m.val * u.val) m.val
  rw [hδ, mul_one, he] at h
  exact h

set_option maxHeartbeats 800000 in
/-- The eigenvalue on the spherical line is the normalized Satake transform. -/
theorem principalSeriesSatake : PrincipalSeriesSatake C := by
  intro h2 χ f hf V v hv
  let B := C.principalSeriesBorel
  let L : V →ₗ[ℂ] ℂ :=
    { toFun := fun x => B.eval χ x 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let F : C.G → ℂ := fun g => f g * L (V.representation g v)
  have hF : Integrable F C.normalizedHaar := by
    have hcont : Continuous F :=
      f.continuous.mul ((Hecke.orbitMap_locallyConstant V.representation (V.2 v)).comp L).continuous
    exact hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (Hecke.TestFunction.isCompact_support f)
        (fun _ hg => (mul_ne_zero_iff.mp hg).1))
  have hK (k : C.K.subgroup) (g : C.G) : F (g * k.val) = F g := by
    have hk : V.representation k.val v = v := hv k
    unfold F
    rw [hf.2 k, map_mul, Module.End.mul_apply, hk]
  have he (m : C.T) (u : C.N) : L (V.representation (m.val * u.val) v) =
      (Real.sqrt (C.borelModulus m) : ℂ) * (χ.toMonoidHom m : ℂ) * L v := by
    change B.eval χ v (1 * (m.val * u.val)) = _
    rw [one_mul]
    exact C.eval_torus_radical χ v m u
  have hi : L (Hecke.integratedAction C.normalizedHaar V.representation V.2 f v) =
      C.satakeTransform f χ.toMonoidHom * L v := by
    refine (Hecke.integratedAction_dual C.normalizedHaar V.representation V.2 f v L).trans ?_
    refine (C.integral_eq_torus_radical h2 hF hK).trans ?_
    unfold satakeTransform
    rw [← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with m
    simp only [F, he, integral_mul_const]
    change (∫ u : C.N, f (m.val * u.val) ∂C.radicalHaar) *
        ((Real.sqrt (C.borelModulus m) : ℂ) * (χ.toMonoidHom m : ℂ) * L v) =
      (∫ u : C.N, f (m.val * u.val) ∂C.radicalHaar) * (χ.toMonoidHom m : ℂ) *
        (Real.sqrt (C.borelModulus m) : ℂ) * L v
    ring
  apply sub_eq_zero.mp
  by_contra hn
  have hs := Hecke.integratedAction_mem_fixedVectors C.normalizedHaar V.representation V.2 hf v
  have hz := B.eval_one_ne_zero_of_mem_fixedVectors (C.principalSeriesBorel_isIwasawa h2).exists_mul_mem
    (χ := χ) ((fixedVectors V.representation C.K.subgroup).sub_mem hs
      ((fixedVectors V.representation C.K.subgroup).smul_mem (C.satakeTransform f χ.toMonoidHom) hv)) hn
  apply hz
  change L (_ - _ • v) = 0
  rw [map_sub, map_smul, smul_eq_mul, hi, sub_self]

end Langlands.BaseChange.Unitary.SimilitudeModel
