import Langlands.Endoscopy.Tempered.MokSummedStatement

/-! # Proof of the restricted summed comparison of Mok, Proposition 7.4.1 -/

noncomputable section
open scoped Classical

namespace Langlands.Endoscopy.Tempered

universe uS uH uM uG uHv uHw uB uR uK uX uF uT uI uP uL uA uZ

namespace MokSummed

open MokComponents

/-- A torsor transported along a group isomorphism. -/
theorem isTorsor_map {A B : Type*} [Group A] [Group B] (e : A ≃* B) {H : Subgroup A}
    {T : Finset A} (h : IsTorsor H T) :
    IsTorsor (H.map e.toMonoidHom) (T.map e.toEquiv.toEmbedding) := by
  obtain ⟨⟨a, ha⟩, hT⟩ := h
  refine ⟨⟨e a, Finset.mem_map_of_mem _ ha⟩, ?_⟩
  intro x₀ h₀ x
  obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_map.1 h₀
  have hx : x ∈ T.map e.toEquiv.toEmbedding ↔ e.symm x ∈ T := by
    rw [Finset.mem_map_equiv]
    rfl
  rw [hx, hT a₀ ha₀, Subgroup.mem_map_equiv]
  simp

/-- The sum over a set of local components, through the isomorphism `x ↦ ẋ`, is the sum
over its image. -/
theorem sum_map_loc {A : Type*} [Group A] {C : ComponentTerms.{uS,uH}} (e : A ≃* C.S)
    (T : Finset A) (f : C.H) :
    ∑ x ∈ T, (C.endo (e x) f - C.op (e x) f) =
      ∑ y ∈ T.map e.toEquiv.toEmbedding, (C.endo y f - C.op y f) := by
  rw [Finset.sum_map]
  rfl

theorem EllipticPair.conclusion {q r : ℕ}
    (E : EllipticPair.{uS,uH,uM,uG,uHv,uHw,uB,uR,uK} q r) :
    E.Conclusion.{uS,uH,uM,uG,uHv,uHw,uB,uR,uK,uX,uF,uT,uI,uP,uL,uA,uZ} := by
  have hc : (1 / 2 ^ (q + r - tIndex q r + 1) : ℂ) ≠ 0 := by
    simp
  obtain ⟨hpiece, hsum⟩ := SpectralSide.vanishing (L := E.Q.spectral) (P := E.P)
    E.identity hc E.Q.embeds E.generic E.factorizes E.expands E.trivialOnlyAtOne
    E.regular E.supplementary
  refine ⟨ComponentTerms.summedOn_of_vanishing hsum, fun f => ?_, fun g F => ?_, ?_⟩
  · rw [sum_map_loc, ← E.ell_eq, ← ComponentTerms.signedSum_of_generic E.generic]
    exact hsum f
  · have h := hpiece g F
    change E.Q.iota g * E.Q.trR g F = 0 at h
    rw [E.iota_eq] at h
    simpa using h
  · rw [E.ell_eq]
    exact isTorsor_map E.loc (isTorsor_ell1 q r)

instance : Subsingleton (Case2 1) := by
  constructor
  intro a b
  induction a using QuotientGroup.induction_on with | H a => ?_
  induction b using QuotientGroup.induction_on with | H b => ?_
  congr 1
  funext i
  exact absurd (Fin.val_eq_zero i.1) i.2

theorem DoubledPair.conclusion (E : DoubledPair.{uS,uH,uM,uG,uHv,uHw,uB,uR,uK}) :
    E.Conclusion.{uS,uH,uM,uG,uHv,uHw,uB,uR,uK,uX,uF,uT,uI,uP,uL,uA,uZ} := by
  have hc : (1 / 8 : ℂ) ≠ 0 := by norm_num
  obtain ⟨hpiece, hsum⟩ := SpectralSide.vanishing
    (L := E.Q.spectralWith fun F =>
      (1 / 8 : ℂ) * (E.leviTerm (E.memberV F) - E.Cv.op 1 (E.memberV F)))
    (P := E.P) E.identity hc E.Q.embeds E.generic E.factorizes E.expands
    E.trivialOnlyAtOne E.regular E.supplementary
  have hcomp : ∀ g, E.leviTerm g - E.Cv.op 1 g = 0 := by
    intro g
    obtain ⟨F, rfl⟩ := E.memberV_surjective g
    have h := hpiece none F
    change (1 / 8 : ℂ) * (E.leviTerm (E.memberV F) - E.Cv.op 1 (E.memberV F)) = 0 at h
    simpa using h
  have : Subsingleton E.Cv.S :=
    ⟨fun a b => E.locV.symm.injective (Subsingleton.elim _ _)⟩
  have hV : ∀ g, E.Cv.signedSum Finset.univ g = 0 := by
    intro g
    rw [ComponentTerms.signedSum_of_generic E.genericV,
      Finset.sum_eq_single (1 : E.Cv.S) (fun b _ hb => absurd (Subsingleton.elim b 1) hb)
        (fun h => absurd (Finset.mem_univ _) h),
      E.descent]
    exact hcomp g
  refine ⟨ComponentTerms.summedOn_of_vanishing hsum, fun f => ?_, fun g F => ?_, hcomp,
    ComponentTerms.summedOn_of_vanishing hV, fun g => ?_, ?_⟩
  · rw [sum_map_loc, ← E.ell_eq, ← ComponentTerms.signedSum_of_generic E.generic]
    exact hsum f
  · have h := hpiece (some g) F
    change E.Q.iota g * E.Q.trR g F = 0 at h
    rw [E.iota_eq] at h
    simpa using h
  · rw [Fintype.sum_equiv E.locV.toEquiv (fun x => E.Cv.endo (E.locV x) g - E.Cv.op (E.locV x) g)
      (fun y => E.Cv.endo y g - E.Cv.op y g) (fun _ => rfl),
      ← ComponentTerms.signedSum_of_generic E.genericV]
    exact hV g
  · rw [E.ell_eq]
    exact isTorsor_map E.loc (isTorsor_ell1 1 1)

theorem ExceptionalPair.conclusion {ι : Type} [Fintype ι] {odd : ι → Bool}
    (hodd : ∀ i, odd i = true) (E : ExceptionalPair.{uS,uH} odd) :
    E.Conclusion.{uS,uH,uX,uF,uT,uI,uP,uL,uA,uZ} := by
  have h523 : ∀ f, ∑ x, ((E.C.sign x : ℤ) : ℂ) *
      (E.C.op x f - E.C.endo (E.C.sPsi * x) f) = 0 := by
    intro f
    have h0 := E.expansion f
    rw [E.trR_eq_zero, E.zeroS_eq_zero, sub_zero] at h0
    simp only [E.iPsi_eq] at h0
    have hfac : ∑ x, ((E.C.sign x : ℤ) : ℂ) * (-1 / 4) *
        (E.C.op x f - E.C.endo (E.C.sPsi * x) f) =
        (-1 / 4) * ∑ x, ((E.C.sign x : ℤ) : ℂ) *
          (E.C.op x f - E.C.endo (E.C.sPsi * x) f) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      ring
    rw [hfac] at h0
    have h1 := h0.symm
    rw [mul_eq_zero, mul_eq_zero] at h1
    rcases h1 with h1 | h1 | h1
    · exact absurd h1 (by simp)
    · norm_num at h1
    · exact h1
  have hsum : ∀ f, E.C.signedSum Finset.univ f = 0 := by
    intro f
    have := ComponentTerms.sum_op_sub_endo (C := E.C) Finset.univ f
    rw [h523 f] at this
    exact neg_eq_zero.1 this.symm
  refine ⟨h523, ComponentTerms.summedOn_of_vanishing hsum, fun f => ?_, ?_⟩
  · rw [Fintype.sum_equiv E.loc.toEquiv (fun x => E.C.endo (E.loc x) f - E.C.op (E.loc x) f)
      (fun y => E.C.endo y f - E.C.op y f) (fun _ => rfl),
      ← ComponentTerms.signedSum_of_generic E.generic]
    exact hsum f
  · rw [levi_eq_top_of_forall_odd hodd, Subgroup.map_top_of_surjective _ E.loc.surjective]
    exact isTorsor_univ rfl

end MokSummed

open MokSummed MokComponents in
theorem mokSummed :
    MokSummedStatement.{uS,uH,uM,uG,uHv,uHw,uB,uR,uK,uX,uF,uT,uI,uP,uL,uA,uZ} :=
  ⟨fun E => E.conclusion, fun E => E.conclusion,
    fun _ _ E => E.conclusion fun _ => rfl, fun _ _ E => E.conclusion fun _ => rfl⟩

end Langlands.Endoscopy.Tempered
