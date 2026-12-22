import Langlands.Endoscopy.Tempered.LeviOrbitCountStatement
import Langlands.Endoscopy.Tempered.CliffordRestrictionProof
import Langlands.BaseChange.TwistedCharacter.LinearIndependence
import Langlands.BaseChange.TwistedCharacter.Exactness
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.CompactCoefficient.GroupTransport

/-! # Counting a Levi orbit by a character test -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis BaseChange
open scoped Classical

universe g r o j t

theorem leviOrbitCount : LeviOrbitCountStatement.{g,r,o,j,t} := by
  intro M _ _ _ _ _ H _ _ _ ν _ F _ Z _ _ π ha J _ C hne I _ label hS onto A d n h
  obtain ⟨f, hf⟩ := exists_twistedDistribution_test_values ν (1 : MulAut H)
    (exists_compact_openSubgroup_symm_mem _ continuous_id 1 (by decide) (fun _ => rfl))
    C.rep C.adm C.irr hne (fun _ => 1) (fun _ _ => rfl)
    (fun _ => Function.injective_id) (fun j => if j ∈ A then 1 else 0)
  simp only [twistedDistribution_one] at hf
  have trace (b : F) : Character.distribution ν ((π b).comp H.subtype) (ha b) f =
      ∑ k, if label b k ∈ A then (1 : ℂ) else 0 := by
    obtain ⟨S⟩ := hS b
    have eq := twistedDistribution_eq_sum_diagonal ν _ (ha b)
      (fun k => C.rep (label b k)) (fun k => C.adm _) S.inc S.proj
      (by ext x; rw [LinearMap.sum_apply]; exact S.total x) 1
    have diag (k : I b) : (S.proj k).toLinearMap ∘ₗ (1 : Module.End ℂ (Z b)) ∘ₗ
        (S.inc k).toLinearMap = 1 := by
      ext x
      exact S.retract k x
    simp only [diag, twistedDistribution_one] at eq
    rw [eq, LinearMap.sum_apply]
    exact Finset.sum_congr rfl (fun k _ => hf (label b k))
  let B := ConnectedLevi.hits label A
  obtain ⟨hd, horbit⟩ := h
  obtain ⟨b₀, k₀, hk⟩ := onto d
  let b : B := ⟨b₀, k₀, hk ▸ hd⟩
  let : Nonempty B := ⟨b⟩
  have hsel : Character.distribution ν (C.rep d) (C.adm d) f = 1 := by
    rw [hf, ite_eq_left hd]
  apply Nat.cast_injective (R := ℂ)
  push_cast
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a => ∃ k, label a k ∈ A)]
  have hzero : ∑ a : {a : F // ¬ ∃ k, label a k ∈ A},
      ∑ k, (if label a.val k ∈ A then (1 : ℂ) else 0) = 0 := by
    exact Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun k _ => ite_eq_right (fun hk => a.property ⟨k, hk⟩)
  rw [hzero, add_zero]
  simp_rw [← trace]
  rcases horbit with ⟨rfl, hsing, he⟩ | ⟨rfl, ε, c, hε, h2, cov, hc, hp, hirr, hdist,
      hsub, hpair, d', hd', he⟩
  · let : Unique B := uniqueOfSubsingleton b
    rw [Fintype.sum_unique, ← Character.distribution_eq_of_equiv ν (C.adm d)
      (ha (default : B).val) (he default).some, hsel, Nat.cast_one]
  · have hsum := (cliffordRestriction.{g,r,r,o} H ν ε c hε h2 cov hc hp (C.rep d)
        (C.adm d)).2 (C.irr d) (fun a : B => π a.val) (fun a => ha a.val)
        hirr hdist hsub hpair f
    have ha' := isAdmissible_comp_continuousMulEquiv (C.rep d) c (C.adm d)
    rw [hsum, outerAverage, map_smul, map_add, smul_eq_mul,
      ← Character.distribution_comp_automorphism ν (C.rep d) c hp (C.adm d) ha' f,
      Character.distribution_eq_of_equiv ν ha' (C.adm d') he.some, hsel, hf, ite_eq_left hd']
    norm_num

end Langlands.Endoscopy.Tempered
