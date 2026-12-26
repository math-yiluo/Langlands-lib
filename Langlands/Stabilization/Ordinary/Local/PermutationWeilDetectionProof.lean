import Langlands.Stabilization.Ordinary.Local.PermutationWeilDetection
import Langlands.Stabilization.Ordinary.Local.AbsoluteWeilInflationProof
import Langlands.ClassFieldTheory.Global.LocalUnitVanishing
import Langlands.Global.Arithmetic.ChebotarevDegreeOne

/-! # Vanishing of a locally neutral permutation cocycle -/

open Langlands.Global Langlands.Global.CompletionPadic Langlands.Global.AdelicFunctoriality
open Langlands.ClassFieldTheory.Global Langlands.Endoscopy.TwistedConjugacy Filter
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

namespace PermutationWeilDetection

variable {c : FundamentalClass.ClassFamily.{u}} {E : Type u} [Field E] [NumberField E]
  {Ω : Type u} [Field Ω] [Algebra E Ω] {h : FundamentalClass.Restriction c}
  (S : WeilMapSystem c E Ω h) (K : FiniteGaloisIntermediateField E Ω)

private theorem degree_one_below (v : FinitePlace K) (hv : v.asIdeal.absNorm.Prime) :
    (v.under (𝓞 E)).asIdeal.absNorm.Prime := by
  have : v.asIdeal.LiesOver (v.under (𝓞 E)).asIdeal := ⟨rfl⟩
  have hp := Nat.prime_iff.mp hv
  rw [← Ideal.absNorm_pow_inertiaDeg (v.under (𝓞 E)).asIdeal v.asIdeal] at hp
  exact Nat.prime_iff.mpr (prime_pow_iff.mp hp).1

set_option maxHeartbeats 1200000 in
private theorem hits (θ : ∀ v : FinitePlace E,
    Langlands.Weil.Local.localWeilGroup (padicField v) →ₜ* S.WeilGroup)
    (hθ : ∀ v, S.IsLocalWeilMap v (θ v)) (B : Finset (FinitePlace E))
    (σ : K ≃ₐ[E] K) :
    let π := (projection c E K).comp (S.levelHom K)
    ∃ t : K ≃ₐ[E] K, ∃ v : FinitePlace E, v ∉ B ∧ v.asIdeal.absNorm.Prime ∧
      ∃ g, π (θ v g) = t * σ * t⁻¹ := by
  intro π
  obtain ⟨v, hv, hp, w, hw, _, hσ⟩ := chebotarevDegreeOne E K σ B
  let : w.asIdeal.LiesOver v.asIdeal := hw
  obtain ⟨r, x, hx⟩ := AbsoluteWeilInflation.local_at S K v (θ v) (hθ v) ⟨w, hw⟩
  have hmem : σ ∈ ((projection c E K).comp (S.conjLevelMap K x (θ v)).toMonoidHom).range := by
    rw [range_projection_comp_eq hx, mem_range_decompositionHom_iff_mem_stabilizer]
    exact IsArithFrobAt.mem_stabilizer (R := 𝓞 E) hσ
  obtain ⟨g, hg⟩ := hmem
  refine ⟨(projection c E K x)⁻¹, v, hv, hp, g, ?_⟩
  change projection c E K (S.conjLevelMap K x (θ v) g) = σ at hg
  rw [S.conjLevelMap_apply, map_mul, map_mul, map_inv] at hg
  change projection c E K (S.toLevel K (θ v g)) = _
  rw [← hg]
  group

end PermutationWeilDetection

open PermutationWeilDetection

set_option maxHeartbeats 2400000 in
/-- Local testing on the indicated sets of finite places detects the neutral class. -/
theorem permutationWeilDetection : PermutationWeilDetectionStatement.{u,v,w} := by
  classical
  intro c E _ _ Ω _ _ h S hs θ hθ K A _ _ _ _ _ _ I _ e he π ha z hz localNeutral trivialClass
  have restrict (htriv : trivialClass) (v : FinitePlace E) : localNeutral v := by
    unfold trivialClass at htriv
    rw [eq_comm, neutral, Quotient.eq] at htriv
    obtain ⟨a, h⟩ := htriv
    refine ⟨a, fun g => ?_⟩
    have heq : z.val (θ v g) = a⁻¹ * 1 * (θ v g • a) := h (θ v g)
    rwa [mul_one] at heq
  have detect (ht : ∀ᶠ v : FinitePlace E in cofinite,
      v.asIdeal.absNorm.Prime → localNeutral v) : trivialClass := by
    let B := (eventually_cofinite.mp ht).toFinset
    have hB (v : FinitePlace E) (hv : v ∉ B) : v.asIdeal.absNorm.Prime → localNeutral v := by
      by_contra hn
      exact hv ((eventually_cofinite.mp ht).mem_toFinset.mpr hn)
    have hk : ∀ᶠ w : FinitePlace K in cofinite, w.asIdeal.absNorm.Prime →
        localNeutral (w.under (𝓞 E)) := by
      filter_upwards [RelativeWeilInflation.split_test (E := K) B] with w hw hp
      exact hB _ (hw hp).1 (degree_one_below K w hp)
    obtain ⟨d, ⟨hd, hn⟩, _⟩ := (absoluteWeilInflation c E Ω h S hs θ hθ K A I e ha z hz).1 hk
    let R : Set (K ≃ₐ[E] K) := {σ | ∃ v : FinitePlace E, v ∉ B ∧ v.asIdeal.absNorm.Prime ∧
      ∃ g, π (θ v g) = σ}
    have hR : ∀ σ : K ≃ₐ[E] K, ∃ t, t * σ * t⁻¹ ∈ R := hits S K θ hθ B
    have hf := (frobeniusDetection.{v,u,w}).2 (K ≃ₐ[E] K) I A e.toMulEquiv he R hR d
    apply hn.mp
    apply hf.2.mp
    apply hf.1.mp
    rintro _ ⟨v, hv, hp, g, rfl⟩
    obtain ⟨a, hl⟩ := hB v hv hp
    refine ⟨a, ?_⟩
    exact (hd _).trans ((hl g).trans (congrArg (a⁻¹ * ·) (ha _ a)))
  refine ⟨⟨detect, fun ht => Eventually.of_forall fun v _ => restrict ht v⟩, ?_⟩
  intro F _ _ _ _ V B
  refine ⟨fun H => detect ?_, fun ht v _ _ _ => restrict ht v⟩
  filter_upwards [RelativeWeilInflation.split_test (E := E) V,
    (Finset.finite_toSet B).compl_mem_cofinite] with v hv hb hp
  exact H v hb (hv hp).1 (hv hp).2

end Langlands.Stabilization.Ordinary.Local
