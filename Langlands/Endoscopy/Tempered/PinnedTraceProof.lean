import Langlands.Endoscopy.Tempered.PinnedTraceStatement
import Langlands.Representation.Whittaker.Transport
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.LinearAlgebra.FiniteRankTraceExact

/-! # Diagonal blocks and the trace on the Whittaker space -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker

universe g x v i

namespace PinnedTrace
variable {G : Type g} [Group G] [TopologicalSpace G]
    {X : Type x} [AddCommGroup X] [Module ℂ X]
    {R : Representation ℂ G X} (D : Splitting.{g,x,v,i} R)
    (U : Subgroup G) (χ : U →* ℂˣ)

/-- Restrict a functional to each copy in the splitting. -/
def decompose : functionals U χ R ≃ₗ[ℂ] (∀ a, functionals U χ (D.rep a)) where
  toFun ℓ a := functionalsComap (D.inc a) ℓ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ∑ a, functionalsComap (D.proj a) (z a)
  left_inv ℓ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    rw [Submodule.coe_sum, LinearMap.sum_apply]
    exact (map_sum ℓ.val (fun a => D.inc a (D.proj a y)) Finset.univ).symm.trans
      (congrArg ℓ.val (D.total y))
  right_inv z := by
    funext a
    simp only [map_sum]
    rw [Finset.sum_eq_single a]
    · apply Subtype.ext
      apply LinearMap.ext
      intro y
      exact congrArg (z a).val (D.retract a y)
    · intro i _ hi
      apply Subtype.ext
      apply LinearMap.ext
      intro y
      exact (congrArg (z i).val (D.orthogonal i a hi y)).trans (map_zero _)
    · simp

private theorem diagonal_value (T : R.IntertwiningMap R) (ε : G)
    (h : ∀ ℓ : functionals U χ R, ∀ y, ℓ.val (T (R ε y)) = ℓ.val y)
    (a : D.I) (hd : Outer.AtMostOne U χ (D.rep a)) (c t : ℂ)
    (hc : ∀ y, D.proj a (T (D.inc a y)) = c • y)
    (ht : Outer.ActsBy ε U χ (D.rep a) t) :
    c * t = (Module.finrank ℂ (functionals U χ (D.rep a)) : ℂ) := by
  by_cases hs : Subsingleton (functionals U χ (D.rep a))
  · rw [ht.1 hs, mul_zero, Module.finrank_zero_of_subsingleton, Nat.cast_zero]
  have hn := not_subsingleton_iff_nontrivial.mp hs
  obtain ⟨ℓ,hℓ⟩ := exists_ne (0 : functionals U χ (D.rep a))
  have he : (c * t) • ℓ.val = ℓ.val := by
    rw [← smul_smul, ← ht.2 ℓ]
    apply LinearMap.ext
    intro y
    have H := h (functionalsComap (D.proj a) ℓ) (D.inc a y)
    change ℓ.val (D.proj a (T (R ε (D.inc a y)))) = ℓ.val (D.proj a (D.inc a y)) at H
    rw [← (D.inc a).isIntertwining, hc, map_smul, D.retract] at H
    exact H
  rw [hd.resolve_left hs, Nat.cast_one]
  exact smul_left_injective ℂ (show ℓ.val ≠ 0 from fun e => hℓ (Subtype.ext e))
    (he.trans (one_smul ℂ ℓ.val).symm)

private theorem scalarDiagonal (T : R.IntertwiningMap R) (a : D.I) :
    ∃ c : ℂ, ∀ y, D.proj a (T (D.inc a y)) = c • y := by
  obtain ⟨c, hc, _⟩ := admissibleSchur_scalarEndomorphism (D.rep a) (D.adm a) (D.irr a)
    ((D.proj a).comp (T.comp (D.inc a)))
  exact ⟨c, fun y => congrArg (fun f : (D.rep a).IntertwiningMap (D.rep a) => f y) hc⟩

variable [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G]
    [TotallyDisconnectedSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [μ.IsHaarMeasure]

private theorem traceExpansion (ha : IsAdmissible R)
    (T : R.IntertwiningMap R) (c : D.I → ℂ)
    (hc : ∀ a y, D.proj a (T (D.inc a y)) = c a • y) (f : SchwartzBruhat G) :
    BaseChange.twistedDistribution μ R ha T.toLinearMap f =
      ∑ a, c a * Character.distribution μ (D.rep a) (D.adm a) f := by
  let F : finiteRankEnd X :=
    ⟨(Character.finiteRankIntegratedAction μ R ha f).val.comp T.toLinearMap,
      (Character.finiteRankIntegratedAction μ R ha f).property.comp_right T.toLinearMap⟩
  let P (a : D.I) := (D.proj a).toLinearMap.comp F.val
  have hp (a : D.I) : (P a).HasNoetherianRange := F.property.comp_left _
  let S (a : D.I) : finiteRankEnd X :=
    ⟨(D.inc a).toLinearMap.comp (P a), (hp a).comp_left _⟩
  have hF : F = ∑ a, S a := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    apply LinearMap.ext
    intro y
    rw [LinearMap.sum_apply]
    exact (D.total (F.val y)).symm
  change FiniteRankEnd.trace F = _
  rw [hF, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hdiag : (⟨(P a).comp (D.inc a).toLinearMap, (hp a).comp_right _⟩ :
      finiteRankEnd (D.V a)) =
      c a • Character.finiteRankIntegratedAction μ (D.rep a) (D.adm a) f := by
    apply Subtype.ext
    apply LinearMap.ext
    intro y
    change D.proj a (Hecke.integratedAction μ R ha.1 f (T (D.inc a y))) =
      c a • Hecke.integratedAction μ (D.rep a) (D.adm a).1 f y
    rw [Hecke.integratedAction_intertwiner μ ha.1 (D.adm a).1, hc, map_smul]
  exact (FiniteRankEnd.trace_comp_of_hasNoetherianRange (P a) (hp a)
    (D.inc a).toLinearMap).trans (by rw [hdiag, map_smul]; rfl)

end PinnedTrace

open PinnedTrace in
theorem pinnedTrace : PinnedTraceStatement.{g,x,v,i} := by
  intro G _ _ _ _ _ _ _ _ μ _ X _ _ R ha T D ε U χ h hdim n b f ht
  have : ∀ a, FiniteDimensional ℂ (functionals U χ (D.rep a)) := by
    intro a
    rcases hdim a with hs | hd
    · infer_instance
    · exact Module.finite_of_finrank_pos (by rw [hd]; exact one_pos)
  choose c hc using scalarDiagonal D T
  rw [(decompose D U χ).finrank_eq, Module.finrank_pi_fintype, Nat.cast_sum]
  simp only [traceExpansion D μ ha T c hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← diagonal_value D U χ T ε h a (hdim a) _ _ (hc a) (ht a), Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

end Langlands.Endoscopy.Tempered
