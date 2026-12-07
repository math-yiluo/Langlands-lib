import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviRealStandard
import Langlands.Representation.Archimedean.RealTemperedFormProof
import Langlands.Representation.Archimedean.RealDiscreteMinorCyclic

/-!
# Unitarizability of tempered blocks of `GL_n(ℝ)`

The compact-picture pairing of a real standard module with its Fourier-lifted vectors is
Hermitian and positive definite. At exponent zero the Lie identity for this pairing is
skewness, so the form transfers to every irreducible admissible tempered block.
See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.LocalFactor.Archimedean
open RealTemperedForm RealTemperedCommutantReduction RealPrincipalSeriesDuality
open RealBlockRotation RealInducedBlockBound RealInducedTorusCore RealLeviModes
open RealBlockJacquet RealInducedStandardBound RealLinkedJacquetStages

set_option autoImplicit false

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] measurableSpaceK

section Form

variable {n : ℕ} {ds es : List RealBlock}
  {T : KF n es →ₗ[ℂ] KF n ds} {S : KF n ds →ₗ[ℂ] KF n es} {L : List (Slot n)}
  {W : List ℤ → ℕ}

private theorem form_self_real_nonneg (hTS : ∀ f, T (S f) = f)
    (hL : L.Pairwise Slot.Disjoint)
    (hW : ∀ (J : List ℤ), J.length = L.length → ∀ (u : KF n es)
      (k : Langlands.GeneralLinear n ℝ), k ∈ unitaryCompact ℝ n →
        coeffs (withModes L J) ((T u : KF n ds) : Langlands.GeneralLinear n ℝ → ℂ) k =
          (W J : ℂ) * coeffs (withModes L J) (u : Langlands.GeneralLinear n ℝ → ℂ) k)
    (f : KF n ds) : ∃ q : ℝ, 0 ≤ q ∧ form S f f = (q : ℂ) := by
  obtain ⟨D, hD⟩ := exists_hasDegree (continuous_coe f) f.2.2 L
  let F : Langlands.GeneralLinear n ℝ → ℂ := f
  let v : Langlands.GeneralLinear n ℝ → ℂ := (S f : KF n es)
  let c : ℝ := (2 * Real.pi)⁻¹ ^ L.length
  let Q : Langlands.GeneralLinear n ℝ → ℝ := fun g => ∑ J ∈ modeLists D L.length,
    (W J : ℝ) * ‖coeffs (withModes L J) v g‖ ^ 2
  have hc : (c : ℂ) = (2 * (Real.pi : ℂ))⁻¹ ^ L.length := by
    unfold c
    push_cast
    rfl
  have hpt (k : unitaryCompact ℝ n) :
      coeffs (zeroModes L) (fun y => F y * conj (v y)) k = (c : ℂ) * (Q k : ℂ) := by
    rw [coeffs_zeroModes_mul_conj_eq_sum D hL (continuous_coe f) f.2.2 hD
      (continuous_coe (S f)) k.2, hc]
    congr 1
    push_cast [Q]
    refine Finset.sum_congr rfl fun J hJ => ?_
    have hrel := hW J (mem_modeLists hJ).1 (S f) k k.2
    rw [hTS] at hrel
    rw [hrel, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast
    rfl
  refine ⟨c * (c * ∫ k : unitaryCompact ℝ n, Q k ∂haarK n), ?_, ?_⟩
  · have hc0 : 0 ≤ c := by unfold c; positivity
    exact mul_nonneg hc0 (mul_nonneg hc0 (integral_nonneg fun k =>
      Finset.sum_nonneg fun J _ => by positivity))
  have hcont : Continuous fun y => F y * conj (v y) :=
    (continuous_coe f).mul (Complex.continuous_conj.comp (continuous_coe (S f)))
  calc
    form S f f = ∫ k : unitaryCompact ℝ n, F k * conj (v k) ∂haarK n := rfl
    _ = (c : ℂ) * ∫ k : unitaryCompact ℝ n, c * (Q k : ℂ) ∂haarK n := by
      rw [integral_eq_inv_mul_coeffs_zeroModes hcont L, ← hc,
        integral_congr_ae (Filter.Eventually.of_forall hpt)]
    _ = _ := by
      rw [integral_const_mul, integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_mul]

/-- The positive invariant form of a real standard module from compact Fourier chain data.
It is `RealTemperedForm.form S` with the arguments reversed. -/
def realStandardUnitaryForm (hTS : ∀ f, T (S f) = f)
    (hSK : ∀ (k : Matrix.unitaryGroup (Fin n) ℝ) (f : KF n ds),
      S (realStandardRep n ds k f) = realStandardRep n es k (S f))
    (hL : L.Pairwise Slot.Disjoint)
    (hW : ∀ (J : List ℤ), J.length = L.length → ∀ (u : KF n es)
      (k : Langlands.GeneralLinear n ℝ), k ∈ unitaryCompact ℝ n →
        coeffs (withModes L J) ((T u : KF n ds) : Langlands.GeneralLinear n ℝ → ℂ) k =
          (W J : ℂ) * coeffs (withModes L J) (u : Langlands.GeneralLinear n ℝ → ℂ) k) :
    InvariantPositiveForm (realStandardRep n ds) where
  inner f h := form S h f
  conj_inner_symm f h := by
    change conj (form S f h) = form S h f
    have him (v : KF n ds) : (form S v v).im = 0 := by
      obtain ⟨q, -, hq⟩ := form_self_real_nonneg hTS hL hW v
      rw [hq, Complex.ofReal_im]
    have hadd := him (f + h)
    simp only [map_add, LinearMap.add_apply, Complex.add_im, him, zero_add, add_zero] at hadd
    have hI := him (f + Complex.I • h)
    simp only [map_add, LinearMap.add_apply, LinearMap.map_smulₛₗ, RingHom.id_apply,
      LinearMap.smul_apply, smul_eq_mul, Complex.conj_I,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, him] at hI
    apply Complex.ext <;> simp only [Complex.conj_re, Complex.conj_im] <;> linarith
  re_inner_nonneg f := by
    obtain ⟨q, hq, heq⟩ := form_self_real_nonneg hTS hL hW f
    change 0 ≤ (form S f f).re
    rw [heq, Complex.ofReal_re]
    exact hq
  add_left f g h := map_add (form S h) f g
  smul_left f h c := by
    change form S h (c • f) = conj c * form S h f
    rw [LinearMap.map_smulₛₗ, smul_eq_mul]
  definite f hf := eq_zero_of_integral_mul_conj hTS hL hW f hf
  invariant k f h := form_rep S hSK k h f

end Form

set_option backward.isDefEq.respectTransparency false in
/-- A standard module whose list has the correct rank and real exponents zero is
infinitesimally unitarizable. -/
theorem realStandard_isUnitarizable_of_tempered {n : ℕ} {ds : List RealBlock}
    (hrank : realRank ds = n) (htemp : ∀ x ∈ ds, realBlockExponent x = 0) :
    IsRealUnitarizableGKModule n (realStandardRep n ds) (realStandardLie n ds) := by
  have hch : ChainData n 0 (ds.flatMap repl) ds := by
    have h := chain ds [] (by simpa only [List.nil_append] using hrank)
    simpa only [List.nil_append, show realRank ([] : List RealBlock) = 0 from rfl] using h
  obtain ⟨T, S, L, W, hTS, hSK, hTL, hL, -, hW⟩ := hch
  refine ⟨realStandardUnitaryForm hTS hSK hL hW, fun X f h => ?_⟩
  change form S h (realStandardLie n ds (1 ⊗ₜ X) f) +
    form S (realStandardLie n ds (1 ⊗ₜ X) h) f = 0
  have hconst : detPow n (-(2 * (0 : ℝ) : ℂ)) = fun _ => 1 := by
    funext g
    simp only [Complex.ofReal_zero, mul_zero, neg_zero, detPow_zero]
  have hlie := form_lie 0 htemp hrank hTS hTL hL hW X h f
  rw [hconst, RealDiscreteMinorCyclic.rightDerivative_const, Pi.zero_apply, neg_zero,
    zero_mul] at hlie
  rw [add_comm]
  exact hlie

/-- A tempered Langlands list for an irreducible admissible block gives an isomorphism
from its real standard module to the block. -/
theorem exists_realTemperedBlockEquiv {n : ℕ} {b : Block ℝ n} {ds : List RealBlock}
    (hb : b.IsIrreducibleAdmissible) (hds : IsRealLanglandsParameter b ds)
    (htemp : ∀ x ∈ ds, realBlockExponent x = 0) :
    ∃ E : KF n ds ≃ₗ[ℂ] b.KFinite,
      IsRealStandardIntertwiner n b.gkRep b.gkLie ds E.toLinearMap := by
  obtain ⟨hrank, -, -, A, hA0, hA⟩ := hds
  have hirr := realTemperedStandardIrreducible n ds hrank
    (fun x hx y hy => by rw [htemp x hx, htemp y hy])
  have hinj : Function.Injective A := by
    rw [← LinearMap.ker_eq_bot]
    rcases hirr.2 _ hA.isGKSubmodule_ker.1 hA.isGKSubmodule_ker.2 with he | he
    · exact he
    · exact absurd (LinearMap.ker_eq_top.mp he) hA0
  exact ⟨LinearEquiv.ofBijective A ⟨hinj, hA.surjective hb.1 hA0⟩, hA⟩

/-- Irreducible admissible tempered real blocks are unitarizable. -/
theorem real_isUnitarizable_of_isTemperedBlock (n : ℕ) (b : Block ℝ n)
    (hb : b.IsIrreducibleAdmissible) (ht : IsTemperedBlock realParameterSystem b) :
    realParameterSystem.IsUnitarizable b := by
  obtain ⟨ds, hds, htemp⟩ := ht
  change IsRealLanglandsParameter b ds at hds
  obtain ⟨E, hE⟩ := exists_realTemperedBlockEquiv hb hds htemp
  have hK (k : Matrix.unitaryGroup (Fin n) ℝ) (f : b.KFinite) :
      E.symm (b.gkRep k f) = realStandardRep n ds k (E.symm f) := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    change b.gkRep k f = E.toLinearMap (realStandardRep n ds k (E.symm f))
    rw [hE.map_realStandardRep]
    change b.gkRep k f = b.gkRep k (E (E.symm f))
    rw [LinearEquiv.apply_symm_apply]
  have hLie (X : Matrix (Fin n) (Fin n) ℝ) (f : b.KFinite) :
      E.symm (b.gkLie (1 ⊗ₜ X) f) = realStandardLie n ds (1 ⊗ₜ X) (E.symm f) := by
    apply E.injective
    rw [LinearEquiv.apply_symm_apply]
    change b.gkLie (1 ⊗ₜ X) f =
      E.toLinearMap (realStandardLie n ds (1 ⊗ₜ X) (E.symm f))
    rw [hE.map_realStandardLie]
    change b.gkLie (1 ⊗ₜ X) f = b.gkLie (1 ⊗ₜ X) (E (E.symm f))
    rw [LinearEquiv.apply_symm_apply]
  let A : b.gkRep.IntertwiningMap (realStandardRep n ds) :=
    { toLinearMap := E.symm.toLinearMap
      isIntertwining' := fun k => LinearMap.ext (hK k) }
  obtain ⟨β, hβ⟩ := realStandard_isUnitarizable_of_tempered hds.1 htemp
  refine ⟨β.comap A E.symm.injective, fun X f h => ?_⟩
  change β.inner (E.symm (b.gkLie (1 ⊗ₜ X) f)) (E.symm h) +
    β.inner (E.symm f) (E.symm (b.gkLie (1 ⊗ₜ X) h)) = 0
  rw [hLie, hLie]
  exact hβ X (E.symm f) (E.symm h)

end Langlands.NormalizedIntertwining.Archimedean
