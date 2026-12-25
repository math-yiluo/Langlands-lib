import Langlands.Stabilization.Spectral.AdelicMultiplierSeparation
import Langlands.Stabilization.Spectral.AdelicDecompositionProof
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! # Separating the grouped traces by multiplier powers and the Hecke algebra -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Spectral

open Global TraceFormula.TwistedDiscrete Shimura Shimura.LevelHecke

universe v w

private theorem isolate_by_powers {J : Type*} {u m : J → ℂ} (k : J)
    (hu : Summable (fun j => ‖u j‖)) (hk : m k = 1)
    (hlt : ∀ j, u j ≠ 0 → j ≠ k → ‖m j‖ < 1)
    (hz : ∀ n : ℕ, ∑' j, m j ^ n * u j = 0) : u k = 0 := by
  classical
  have hlim : Tendsto (fun n : ℕ => ∑' j, m j ^ n * u j) atTop
      (𝓝 (∑' j, if j = k then u k else 0)) := by
    refine tendsto_tsum_of_dominated_convergence hu ?_ (Eventually.of_forall ?_)
    · intro j
      by_cases hj : j = k
      · simp [hj, hk]
      rw [ite_eq_right hj]
      by_cases h : u j = 0
      · simp [h]
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hlt j h hj)).mul_const (u j)
    · intro n j
      by_cases hj : j = k
      · simp [hj, hk]
      by_cases h : u j = 0
      · simp [h]
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) (hlt j h hj).le)
  rw [(hasSum_ite_eq k (u k)).tsum_eq] at hlim
  exact tendsto_nhds_unique hlim (by simp only [hz, tendsto_const_nhds])

private theorem isolate_algHom {B : Type*} [Semiring B] [Algebra ℂ B]
    {u : (B →ₐ[ℂ] ℂ) → ℂ} (hfin : (Function.support u).Finite)
    (hz : ∀ b : B, ∑' c, u c * c b = 0) (c : B →ₐ[ℂ] ℂ) : u c = 0 := by
  classical
  have h : ∑ d ∈ hfin.toFinset, u d • d.toLinearMap = 0 := by
    apply LinearMap.ext
    intro b
    have hb := hz b
    rw [tsum_eq_sum (s := hfin.toFinset)] at hb
    · simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        AlgHom.toLinearMap_apply, LinearMap.zero_apply] using hb
    · intro d hd
      have hzero : u d = 0 := by simpa [Function.mem_support] using hd
      rw [hzero, zero_mul]
  by_contra hc
  exact hc (linearIndependent_iff'.mp (linearIndependent_algHom_toLinearMap ℂ B ℂ)
    hfin.toFinset u h c (hfin.mem_toFinset.mpr hc))

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G}

theorem AdelicOmegaRep.character_of_integrated_smul (π : AdelicOmegaRep.{0,v} D)
    {f g : D.Test} {z : ℂ} (h : π.integrated g = z • π.integrated f) :
    π.character g = z * π.character f := by
  have he : π.twistedOperator g = z • π.twistedOperator f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    change π.integrated g (π.twist x.val) = z • π.integrated f (π.twist x.val)
    rw [h]
    rfl
  rw [character, he, map_smul]
  rfl

namespace AdelicSpectrum

variable {K : AdelicLevels F G} {ram V : Finset (FinitePlace F)} {I : Type w}
  (S : AdelicSpectrum.{v,w} D K ram I) {E : Set D.Test} {a : I → ℂ}

local notation "InfChar" => CanonicalInfinitesimalCharacter F G D.smooth

theorem traceAt_of_multiplier {f g : D.Test} {m : InfChar → ℂ}
    (hg : ∀ i, (S.rep i).integrated g = m (S.infinitesimal i) • (S.rep i).integrated f)
    (a : I → ℂ) (ν : InfChar) : S.traceAt a ν g = m ν * S.traceAt a ν f := by
  unfold traceAt
  rw [← tsum_mul_left]
  apply tsum_congr
  intro i
  by_cases hi : S.infinitesimalPart a ν i = 0
  · simp [hi]
  rw [(S.rep i).character_of_integrated_smul (hg i), (S.infinitesimalPart_ne_zero.mp hi).1,
    mul_left_comm]

theorem trace_part_of_hecke {f g : D.Test} {b : LevelHeckeAlgebra ℂ (K.away V).subgroup}
    (hg : ∀ i c, (S.rep i).HasSphericalLabel K V c →
      (S.rep i).integrated g = c b • (S.rep i).integrated f)
    (a : I → ℂ) (ν : InfChar) (c : K.Character V) :
    S.trace (S.part a V ν c) g = S.trace (S.part a V ν c) f * c b := by
  rw [S.trace_part, S.trace_part, ← tsum_mul_right]
  apply tsum_congr
  intro i
  by_cases hi : S.part a V ν c i = 0
  · simp [hi]
  rw [(S.rep i).character_of_integrated_smul (hg i c (S.part_ne_zero.mp hi).1),
    mul_comm (c b), mul_assoc]

theorem AdmitsMultiplier.iterate {m : InfChar → ℂ} (hm : S.AdmitsMultiplier E m)
    (f : D.Test) (hf : f ∈ E) (n : ℕ) :
    ∃ g ∈ E, ∀ ν, S.traceAt a ν g = m ν ^ n * S.traceAt a ν f := by
  induction n with
  | zero => exact ⟨f, hf, fun ν => by rw [pow_zero, one_mul]⟩
  | succ n ih =>
    obtain ⟨g, hg, ht⟩ := ih
    obtain ⟨k, hk, he⟩ := hm g hg
    refine ⟨k, hk, fun ν => ?_⟩
    rw [S.traceAt_of_multiplier he, ht, pow_succ', mul_assoc]

end AdelicSpectrum

theorem adelicMultiplierSeparation : AdelicMultiplierSeparationStatement.{v,w} := by
  intro F _ _ G _ _ _ D K ram I S N a ha E hglobal hinf hpeak hv
  have hfirst : ∀ f ∈ E, ∀ ν, S.traceAt a ν f = 0 := by
    intro f hf ν
    obtain ⟨T, hT⟩ := hinf f hf
    obtain ⟨U, hU⟩ := hglobal f hf
    obtain ⟨R, hR, hr⟩ := ha.real_bound T
    have hb : ∀ ξ, S.traceAt a ξ f ≠ 0 → D.IsHermitian ξ ∧ N.realSize ξ ≤ R := by
      intro ξ hξ
      have hex : ∃ i, S.infinitesimalPart a ξ i * (S.rep i).character f ≠ 0 := by
        by_contra! hz
        exact hξ (by simp [AdelicSpectrum.traceAt, hz])
      obtain ⟨i, hi⟩ := hex
      obtain ⟨hp, hχ⟩ := mul_ne_zero_iff.mp hi
      obtain ⟨he, hia⟩ := S.infinitesimalPart_ne_zero.mp hp
      rw [← he]
      exact ⟨ha.hermitian i hia, hr i hia ⟨f, hT, hχ⟩⟩
    by_contra hν
    obtain ⟨m, hm, h1, hlt⟩ := hpeak R hR ν (hb ν hν).1 (hb ν hν).2
    refine hν (isolate_by_powers (u := fun ξ => S.traceAt a ξ f) ν
      (ha.absolute U f hU) h1 (fun ξ hξ => hlt ξ (hb ξ hξ).1 (hb ξ hξ).2) ?_)
    intro n
    obtain ⟨g, hg, he⟩ := AdelicSpectrum.AdmitsMultiplier.iterate S (a := a) hm f hf n
    exact (tsum_congr he).symm.trans (hv g hg)
  refine ⟨hfirst, ?_⟩
  intro V hV hu hHecke f hf ν c
  obtain ⟨U, hU⟩ := hglobal f hf
  refine isolate_algHom (u := fun d => S.trace (S.part a V ν d) f)
    (S.hasSum_trace_parts ha hV hu U f hU ν).2.1 ?_ c
  intro b
  obtain ⟨g, hg, he⟩ := hHecke f hf b
  obtain ⟨U', hU'⟩ := hglobal g hg
  exact (tsum_congr (S.trace_part_of_hecke he a ν)).symm.trans
    ((S.hasSum_trace_parts ha hV hu U' g hU' ν).2.2.tsum_eq.trans (hfirst g hg ν))

end Langlands.Stabilization.Spectral
