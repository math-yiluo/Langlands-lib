import Langlands.Global.Factors.SpectralPairLogLimitStatement
import Langlands.Global.Factors.CuspidalPairLogSeries
import Langlands.Global.Factors.CuspidalPairLandauOrders
import Langlands.Global.Factors.CuspidalPairPartialContinuation
import Langlands.Global.Factors.CuspidalPairAbsoluteConvergence
import Langlands.Global.Factors.CuspidalPairPoleProof
import Langlands.Global.Factors.CuspidalNormPowerTwist
import Langlands.Automorphic.ContragredientSphericalSpectrum
import Langlands.Automorphic.AssociatedPresentationSpectrum

/-!
# The self-pair logarithmic limit for attached spectral systems

Proof of `Langlands.Global.CuspidalSelfPairLogLimitStatement` (Jacquet–Shalika II, (4.1), for a
cuspidal class with itself) from the Library's logarithmic asymptotics of cuspidal pairs.
-/

noncomputable section

set_option autoImplicit false

open Filter Topology

universe u uV

namespace Langlands.Global

open Langlands.Unramified SpectralPairLog
open Automorphic (CuspidalOperatorRealization CuspidalSpectralPresentation OperatorRealization)
open CuspidalPairFunctionalEquation (HasIrreducibleAdmissibleComponents)
open CuspidalPairAbsoluteConvergence

namespace SpectralPairLog

/-- The power trace of the inverse of a scaled spectrum. -/
theorem powerTrace_inv_scale {n : ℕ} (c : ℂˣ) (x : Eigenvalues n) (k : ℕ) :
    Eigenvalues.powerTrace ((Eigenvalues.scale c x).map fun z => z⁻¹) k =
      ((c⁻¹ : ℂˣ) : ℂ) ^ k * Eigenvalues.powerTrace (x.map fun z => z⁻¹) k := by
  unfold Eigenvalues.scale Eigenvalues.powerTrace
  simp only [Sym.coe_map, Multiset.map_map]
  rw [← Multiset.sum_map_mul_left]
  congr 1
  apply Multiset.map_congr rfl
  intro z _
  simp only [Function.comp_apply, mul_inv, Units.val_mul, mul_pow]

/-- The product of the power trace and the inverse power trace does not change under scaling. -/
theorem powerTrace_mul_inv_scale {n : ℕ} (c : ℂˣ) (x : Eigenvalues n) (k : ℕ) :
    Eigenvalues.powerTrace (Eigenvalues.scale c x) k *
        Eigenvalues.powerTrace ((Eigenvalues.scale c x).map fun z => z⁻¹) k =
      x.powerTrace k * Eigenvalues.powerTrace (x.map fun z => z⁻¹) k := by
  rw [Eigenvalues.powerTrace_scale, powerTrace_inv_scale]
  have h : ((c : ℂˣ) : ℂ) ^ k * ((c⁻¹ : ℂˣ) : ℂ) ^ k = 1 := by
    rw [← mul_pow, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_pow]
  calc (c : ℂ) ^ k * x.powerTrace k * (((c⁻¹ : ℂˣ) : ℂ) ^ k *
          Eigenvalues.powerTrace (x.map fun z => z⁻¹) k)
        = ((c : ℂ) ^ k * ((c⁻¹ : ℂˣ) : ℂ) ^ k) *
          (x.powerTrace k * Eigenvalues.powerTrace (x.map fun z => z⁻¹) k) := by ring
    _ = _ := by rw [h, one_mul]

end SpectralPairLog

/-- Jacquet–Shalika I, Lemma (5.2) and Theorem (5.3) (absolute convergence), and Jacquet–Shalika II,
(4.1) (the limit), for a cuspidal class with itself, in the language of attached spectral systems:
outside a suitable finite set the untwisted self-pair series of an attached system converges
absolutely for `Re σ > 1`, and its normalized value tends to `1` as `σ → 1⁺`. -/
theorem cuspidalSelfPair_summable_tendsto (F : Type u) [Field F] [NumberField F]
    [CompactSpace (AdeleQuotient F)] (r : ℕ) (T : CuspidalOperatorRealization F r)
    (s : SpectralSystem (FinitePlace F) (r + 1))
    (hs : CuspidalOperatorRealization.IsoClass.HasSpectralSystem.{u, uV} T.isoClass s) :
    ∃ S₀ : Finset (FinitePlace F), ∀ (S : Finset (FinitePlace F)) (hs' : s.exceptional ⊆ S),
      S₀ ⊆ S →
      (∀ σ : ℂ, 1 < σ.re → Summable fun x => ‖term s s (fun _ => 1) hs' hs' x σ‖) ∧
        Tendsto (normalized s s (fun _ => 1) hs' hs') (𝓝[>] 1) (𝓝 1) := by
  classical
  obtain ⟨T', P, -, rfl⟩ := hs
  obtain ⟨l, hU, hTs, hTcs, hUc, hdual⟩ := NormPowerTwist.exists_normPower_twist T'
  set χ := HeckeCharacter.normPower F (-l) with hχ
  set T₁ := T'.heckeDeterminantTwist χ with hT₁
  have hpres : ∀ T : CuspidalOperatorRealization F r,
      ∃ Q : CuspidalSpectralPresentation.{u, uV} T, HasIrreducibleAdmissibleComponents Q := by
    intro T
    obtain ⟨A, hI, hA⟩ := Automorphic.cuspidalIrreducibleAdmissibleFiniteSliceExistence F r T
    obtain ⟨Q, hQ⟩ := T.exists_presentation_of_finiteSlice A hI hA
    exact Q.exists_small hQ
  obtain ⟨Q, hQ⟩ := hpres T₁
  obtain ⟨Qd, hQd⟩ := hpres T₁.conjugate
  have hasym : CuspidalPairLogAsymptoticsAt.{u, uV} F :=
    CuspidalPairLandauOrders.landauAsymptoticsReduction cuspidalPairAbsoluteConvergence F
      ((CuspidalPairPartialContinuation.partialPairContinuationReduction
        cuspidalPairAbsoluteConvergence).1 CuspidalPairPoles.cuspidalPairPole F)
  refine ⟨Q.exceptional ∪ Qd.exceptional ∪ χ.finiteHeckeDeterminantTail (r + 1), ?_⟩
  intro S hs hS₀
  have hQS : Q.exceptional ⊆ S := fun x hx => hS₀ (by simp only [Finset.mem_union]; tauto)
  have hQdS : Qd.exceptional ⊆ S := fun x hx => hS₀ (by simp only [Finset.mem_union]; tauto)
  have htail : χ.finiteHeckeDeterminantTail (r + 1) ⊆ S := fun x hx =>
    hS₀ (by simp only [Finset.mem_union]; tauto)
  -- The terms are the logarithmic Euler terms of the normalized pair.
  have hterm : ∀ (x : {v : FinitePlace F // v ∉ S} × ℕ) (σ : ℂ),
      term P.spectralSystem P.spectralSystem (fun _ => 1) hs hs x σ =
        logEulerTerm Qd Q hQdS hQS x.1 x.2 σ := by
    intro x σ
    obtain ⟨⟨v, hv⟩, m⟩ := x
    have hvP : v ∉ P.exceptional ∪ χ.finiteHeckeDeterminantTail (r + 1) := by
      simp only [Finset.mem_union, not_or]
      exact ⟨fun h => hv (hs h), fun h => hv (htail h)⟩
    have hvQ : v ∉ Q.exceptional := fun h => hv (hQS h)
    have hvQd : v ∉ Qd.exceptional := fun h => hv (hQdS h)
    have hscale : Q.spectralSystem.eigenvalues v hvQ =
        Eigenvalues.scale (χ.finiteUniformizerValue v)
          (P.spectralSystem.eigenvalues v (fun h => hvP (Finset.mem_union_left _ h))) :=
      (CuspidalSpectralPresentation.spectralSystem_eigenvalues_eq (P.heckeDeterminantTwist χ) Q v
        hvP hvQ).symm
    have hinv := CuspidalOperatorRealization.eigenvalues_eq_map_inv_of_isContragredientOf T₁
      T₁.conjugate Q Qd hdual v hvQ hvQd
    unfold logEulerTerm term
    simp only [one_pow, one_mul]
    have e1 : Qd.spectralSystem.powerTrace v hvQd (m + 1) = Eigenvalues.powerTrace
        ((Eigenvalues.scale (χ.finiteUniformizerValue v)
          (P.spectralSystem.eigenvalues v (fun h => hvP (Finset.mem_union_left _ h)))).map
            fun z => z⁻¹) (m + 1) := by
      unfold SpectralSystem.powerTrace
      rw [hinv, hscale]
    have e2 : Q.spectralSystem.powerTrace v hvQ (m + 1) = Eigenvalues.powerTrace
        (Eigenvalues.scale (χ.finiteUniformizerValue v)
          (P.spectralSystem.eigenvalues v (fun h => hvP (Finset.mem_union_left _ h)))) (m + 1) := by
      unfold SpectralSystem.powerTrace
      rw [hscale]
    rw [e1, e2, mul_comm (Eigenvalues.powerTrace (Sym.map _ _) _), powerTrace_mul_inv_scale]
    rfl
  refine ⟨fun σ hσ => ?_, ?_⟩
  · have h := (cuspidalPairAbsoluteConvergence F r r T₁.conjugate T₁ hUc hU Qd Q S hQdS hQS σ
      hσ).1
    exact h.congr fun x => by rw [hterm x σ]
  · have hlim := (hasym r r T₁.conjugate T₁ hUc hU hTcs hTs Qd Q hQd hQ S hQdS hQS 0).1
      ⟨rfl, rfl, hdual⟩
    refine hlim.congr fun σ => ?_
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    unfold normalized series
    congr 1
    exact tsum_congr fun x => (hterm x σ).symm

/-- Jacquet–Shalika II, (4.1), for a cuspidal class with itself, in the language of attached
spectral systems. -/
theorem cuspidalSelfPairLogLimit : CuspidalSelfPairLogLimitStatement.{u, uV} := by
  intro F _ _ _ r T s hs
  obtain ⟨S₀, h⟩ := cuspidalSelfPair_summable_tendsto.{u, uV} F r T s hs
  exact ⟨S₀, fun S hs' h₀ => (h S hs' h₀).2⟩

end Langlands.Global
