import Langlands.Covering.KazhdanPatterson.KPAdelicSphericalAdjacentConvergence
import Langlands.Covering.KazhdanPatterson.KPAdelicSphericalIntertwining
import Langlands.Group.GL.PermutationInversionComposition
import Langlands.Group.GL.PositiveIntertwiningSpherical

/-! Absolute convergence of spherical adelic intertwining integrals in the inversion-root domain. -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.Global.PrimitiveAdelicHeight
open _root_.MeasureTheory NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {r : ℕ}

private local instance : MeasurableSpace (Adeles K) := borel _
private local instance : BorelSpace (Adeles K) := ⟨rfl⟩
private local instance : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
private local instance : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K

local notation "G" => AdelicGL K r
local notation "U" => UnipotentLiftFamily.identity K r
local notation "W" => kpEisensteinSphericalWeight (K := K) (r := r)

private def orbit (w : Equiv.Perm (Fin r)) (g : G)
    (X : UnitriangularPatternEntry (weylMinusPattern w⁻¹) → Adeles K) : G :=
  (AdelicGL.rational K r (GroupScheme.GeneralLinear.permGL K w))⁻¹ *
    ((unitriangularPatternEquiv (weylMinusPattern w⁻¹) (weylMinusTransitive w⁻¹)).symm X).val.val * g

private theorem integrand_on_pattern (w : Equiv.Perm (Fin r)) (f : G → ℂ) (g : G)
    (Y : permutationInversions r w⁻¹ → Adeles K) :
    borelIntertwiningIntegrand U w f g Y =
      f (orbit w g (Y ∘ (weylMinusEntryEquiv w⁻¹).symm)) :=
  borelIntertwiningIntegrand_eq_compatible U
    (Subgroup.subtype (upperUnipotent r (Adeles K))) (fun _ _ => rfl) w f g Y

private theorem continuous_orbit (w : Equiv.Perm (Fin r)) (g : G) : Continuous (orbit w g) :=
  (continuous_const.mul (continuous_subtype_val.comp (continuous_subtype_val.comp
    (unitriangularPatternHomeomorph (R := Adeles K) (weylMinusPattern w⁻¹)
      (weylMinusTransitive w⁻¹)).symm.continuous))).mul continuous_const

set_option maxHeartbeats 1500000 in
private theorem spherical_integrable_mul_of_add (μ : Measure (Adeles K)) (hμ : IsCovolumeOneAdeleHaar μ)
    {w₁ w₂ : Equiv.Perm (Fin r)} (hlen : permutationInversionCount r (w₁ * w₂) =
      permutationInversionCount r w₁ + permutationInversionCount r w₂)
    (l : Fin r → ℝ) (g : G)
    (hinner : ∀ z, Integrable (borelIntertwiningIntegrand U w₂ (W l) z) (Measure.pi fun _ => μ))
    (houter : Integrable (borelIntertwiningIntegrand U w₁ (W (fun i => l (w₂⁻¹ i))) g)
      (Measure.pi fun _ => μ)) :
    Integrable (borelIntertwiningIntegrand U (w₁ * w₂) (W l) g) (Measure.pi fun _ => μ) := by
  have := hμ.1
  let eT := unitriangularPatternEquiv (R := Adeles K) (weylMinusPattern (w₁ * w₂)⁻¹)
    (weylMinusTransitive (w₁ * w₂)⁻¹)
  let eP := unitriangularPatternEquiv (R := Adeles K) (weylMinusPattern w₁⁻¹)
    (weylMinusTransitive w₁⁻¹)
  let eQ := unitriangularPatternEquiv (R := Adeles K) (weylConjugatePattern w₁ w₂)
    (weylConjugateTransitive w₁ w₂)
  let eS := weylConjugateEntryEquiv hlen
  let F (X : UnitriangularPatternEntry (weylMinusPattern (w₁ * w₂)⁻¹) → Adeles K) :=
    W l (orbit (w₁ * w₂) g X)
  let Φ (X : (UnitriangularPatternEntry (weylConjugatePattern w₁ w₂) → Adeles K) ×
      (UnitriangularPatternEntry (weylMinusPattern w₁⁻¹) → Adeles K)) :=
    eT (unitriangularPatternProduct (weylConjugatePattern w₁ w₂) (weylMinusPattern w₁⁻¹)
      (weylMinusPattern (w₁ * w₂)⁻¹) (weylConjugateTransitive w₁ w₂) (weylMinusTransitive w₁⁻¹)
      (weylMinusTransitive (w₁ * w₂)⁻¹) (weylMinusPattern_mul_iff hlen) (eQ.symm X.1) (eP.symm X.2))
  have hΦ : MeasurePreserving Φ ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ))
      (Measure.pi fun _ => μ) :=
    measurePreserving_unitriangularPatternProduct (weylConjugatePattern w₁ w₂) (weylMinusPattern w₁⁻¹)
      (weylMinusPattern (w₁ * w₂)⁻¹) (weylConjugateTransitive w₁ w₂) (weylMinusTransitive w₁⁻¹)
      (weylMinusTransitive (w₁ * w₂)⁻¹) (weylMinusPattern_mul_iff hlen) weylConjugatePattern_disjoint μ
  have hF : Continuous F :=
    (Complex.continuous_ofReal.comp (continuous_iwasawaWeight K r _)).comp (continuous_orbit _ _)
  let e := (weylMinusEntryEquiv w₂⁻¹).trans eS.symm
  have hsliceEq (XQ : UnitriangularPatternEntry (weylConjugatePattern w₁ w₂) → Adeles K)
      (XP : UnitriangularPatternEntry (weylMinusPattern w₁⁻¹) → Adeles K) :
      F (Φ (XQ, XP)) = borelIntertwiningIntegrand U w₂ (W l) (orbit w₁ g XP) (XQ ∘ e) := by
    rw [integrand_on_pattern]
    have hreindex : (XQ ∘ e) ∘ (weylMinusEntryEquiv w₂⁻¹).symm = XQ ∘ eS.symm := by
      funext i
      simp [e, Function.comp_def]
    rw [hreindex]
    have hc := congrArg Subtype.val (weylPlusConjugate_weylMinusToPlus (R := Adeles K) hlen XQ)
    rw [weylPlusConjugate_val] at hc
    change permutation r (Adeles K) w₁ *
      ((unitriangularPatternEquiv (weylMinusPattern w₂⁻¹) (weylMinusTransitive w₂⁻¹)).symm
        (XQ ∘ eS.symm)).val.val * (permutation r (Adeles K) w₁)⁻¹ = (eQ.symm XQ).val.val at hc
    dsimp only [F, Φ, orbit]
    change W l ((AdelicGL.rational K r (GroupScheme.GeneralLinear.permGL K (w₁ * w₂)))⁻¹ *
      (eT.symm (eT _)).val.val * g) = _
    rw [Equiv.symm_apply_apply, unitriangularPatternProduct_val, Subgroup.coe_mul, ← hc]
    simp only [permGL_eq_permutation, CuspidalPairEisenstein.rational_permutation, map_mul]
    congr 1
    change ((permutation r (Adeles K) w₁ * permutation r (Adeles K) w₂)⁻¹ * _) * g = _
    group
    rfl
  have hslice (XP : UnitriangularPatternEntry (weylMinusPattern w₁⁻¹) → Adeles K) :
      Integrable (fun XQ => F (Φ (XQ, XP))) (Measure.pi fun _ => μ) := by
    have h := (integrable_pi_comp_equiv_iff e.symm μ _).2 (hinner (orbit w₁ g XP))
    exact h.congr (ae_of_all _ fun XQ => (hsliceEq XQ XP).symm)
  let C := borelIntertwiningIntegral U μ w₂ (W l) 1
  let l' (i : Fin r) := l (w₂⁻¹ i)
  have hnorm (XP : UnitriangularPatternEntry (weylMinusPattern w₁⁻¹) → Adeles K) :
      (∫ XQ, ‖F (Φ (XQ, XP))‖ ∂(Measure.pi fun _ => μ)) = (C * W l' (orbit w₁ g XP)).re := by
    calc
      _ = (∫ XQ, F (Φ (XQ, XP)) ∂(Measure.pi fun _ => μ)).re := by
        have hRe :
            (∫ XQ, (F (Φ (XQ, XP))).re ∂(Measure.pi fun _ => μ)) =
              (∫ XQ, F (Φ (XQ, XP)) ∂(Measure.pi fun _ => μ)).re :=
          integral_re (hslice XP)
        rw [← hRe]
        refine integral_congr_ae (ae_of_all _ fun XQ => ?_)
        dsimp only [F, kpEisensteinSphericalWeight]
        simp only [Complex.norm_real, Real.norm_eq_abs, Complex.ofReal_re,
          abs_of_pos (iwasawaWeight_pos K r _ _)]
      _ = (borelIntertwiningIntegral U μ w₂ (W l) (orbit w₁ g XP)).re := by
        congr 1
        simp_rw [hsliceEq]
        exact integral_pi_comp_equiv e.symm μ _
      _ = _ := congrArg Complex.re
        (borelIntertwiningIntegral_kpEisensteinSphericalWeight μ hμ w₂ l (orbit w₁ g XP))
  have hC : Integrable (fun XP => C * W l' (orbit w₁ g XP)) (Measure.pi fun _ => μ) := by
    apply (integrable_pi_comp_equiv_iff (weylMinusEntryEquiv w₁⁻¹) μ _).1
    refine (houter.const_mul C).congr (ae_of_all _ fun Y => ?_)
    exact congrArg (C * ·) (integrand_on_pattern w₁ (W l') g Y)
  have hprod : Integrable (F ∘ Φ) ((Measure.pi fun _ => μ).prod (Measure.pi fun _ => μ)) := by
    apply (integrable_prod_iff' (hF.aestronglyMeasurable.comp_measurePreserving hΦ)).2
    exact ⟨ae_of_all _ hslice, hC.re.congr (ae_of_all _ fun XP => (hnorm XP).symm)⟩
  have hpattern := (hΦ.integrable_comp hF.aestronglyMeasurable).1 hprod
  refine ((integrable_pi_comp_equiv_iff (weylMinusEntryEquiv (w₁ * w₂)⁻¹) μ F).2 hpattern).congr
    (ae_of_all _ fun Y => ?_)
  exact (integrand_on_pattern (w₁ * w₂) (W l) g Y).symm

/-- Inversion-root gaps greater than one suffice for absolute convergence of the
spherical adelic Borel intertwining integral. -/
def KPAdelicSphericalConvergenceStatement : Prop :=
  ∀ (μ : Measure (Adeles K)), IsCovolumeOneAdeleHaar μ →
    ∀ (w : Equiv.Perm (Fin r)) (l : Fin r → ℝ),
      (∀ p ∈ permutationInversions r w, 1 < l p.1 - l p.2) →
      ∀ g : G, Integrable (borelIntertwiningIntegrand U w (W l) g) (Measure.pi fun _ => μ)

set_option maxHeartbeats 1000000 in
theorem integrable_borelIntertwiningIntegrand_kpEisensteinSphericalWeight_of_inversions :
    KPAdelicSphericalConvergenceStatement (K := K) (r := r) := by
  intro μ hμ w l hl g
  induction hm : permutationInversionCount r w using Nat.strong_induction_on generalizing w l g with
  | _ m ih =>
    by_cases hw : w = 1
    · subst w
      have : IsEmpty (permutationInversions r (1 : Equiv.Perm (Fin r))⁻¹) := by
        rw [inv_one, permutationInversions_id_eq_empty]
        infer_instance
      have : IsFiniteMeasure (Measure.pi (fun _ : permutationInversions r
          (1 : Equiv.Perm (Fin r))⁻¹ => μ)) := ⟨by rw [Measure.pi_empty_univ]; exact ENNReal.one_lt_top⟩
      exact (integrable_const (borelIntertwiningIntegrand U 1 (W l) g 0)).congr
        (ae_of_all _ fun Y => congrArg _ (Subsingleton.elim 0 Y))
    obtain ⟨k, k', hk, hdesc⟩ := PositiveSpherical.exists_adjacent_descent hw
    let s := simpleReflection k k'
    let a := w * s
    have has : a * s = w := by
      simp only [a, s, simpleReflection, mul_assoc, Equiv.swap_mul_self, mul_one]
    have hs : permutationInversionCount r s = 1 := permutationInversionCount_simpleReflection hk.symm
    have ha : permutationInversionCount r a + 1 = permutationInversionCount r w :=
      permutationInversionCount_mul_simpleReflection hk.symm hdesc
    have hlen : permutationInversionCount r (a * s) =
        permutationInversionCount r a + permutationInversionCount r s := by rw [has, hs, ha]
    have hklt : k < k' := by
      show k.val < k'.val
      omega
    have hkGap : 1 < l k - l k' :=
      hl (k, k') ((mem_permutationInversions_iff r w _).2 ⟨hklt, hdesc⟩)
    let l' (i : Fin r) := l (s⁻¹ i)
    have haGap (p : Fin r × Fin r) (hp : p ∈ permutationInversions r a) : 1 < l' p.1 - l' p.2 := by
      apply hl (permutationOnPairs s⁻¹ p)
      rw [← has, (permutationInversions_mul_of_length_additive a s hlen).1]
      exact Finset.mem_union.mpr (Or.inr (Finset.mem_map.mpr ⟨p, hp, rfl⟩))
    have haless : permutationInversionCount r a < m := by omega
    rw [← has]
    exact spherical_integrable_mul_of_add μ hμ hlen l g
      (integrable_borelIntertwiningIntegrand_kpEisensteinSphericalWeight_adjacent μ hμ hk.symm l hkGap)
      (ih _ haless a l' haGap g rfl)

end Langlands.KazhdanPatterson
