import Langlands.HarmonicAnalysis.UnitConjugation.SemisimplePolynomialSelector
import Langlands.HarmonicAnalysis.UnitConjugation.SeparableRootOrbit

/-! # Invariant clopen neighbourhoods of semisimple elements -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Function Module Set _root_.Polynomial ConjugationDomain

universe u v

variable {F : Type u} [NontriviallyNormedField F]
  {A : Type v} [NormedRing A] [NormedAlgebra F A]

local notation "C(" s ")" => Subalgebra.centralizer F ({s} : Set A)

private def conjugationAlg (g : Aˣ) : A ≃ₐ[F] A :=
  MulSemiringAction.toAlgEquiv F A (ConjAct.toConjAct g)

private theorem conjugationAlg_apply (g : Aˣ) (x : A) :
    conjugationAlg (F := F) g x = conjugationHomeomorph g x := rfl

private theorem commute_aeval_self (x : A) (q : F[X]) : Commute x (aeval x q) := by
  apply Algebra.commute_of_mem_adjoin_singleton_of_commute (R := F) _ (Commute.refl x)
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨q, rfl⟩

private theorem charpolyCoefficients_zero [FiniteDimensional F A] (i : Fin (finrank F A)) :
    charpolyCoefficients F (0 : A) i = 0 := by
  simp [charpolyCoefficients, LinearMap.charpoly_zero, coeff_X_pow, i.isLt.ne]

variable [CompleteSpace F] [IsUltrametricDist F] [LocallyCompactSpace F] [PerfectField F]
  [FiniteDimensional F A] [IsSemisimpleRing A]

/-- Every sufficiently small slice about a semisimple element contains a representative of
each conjugacy class in some invariant clopen neighbourhood of that element. -/
theorem exists_clopen_neighborhood_conjugate_into_slice [Nontrivial A]
    (s : A) (hs : (Algebra.lmul F A s).IsSemisimple) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set A, IsClopen V ∧ s ∈ V ∧
      (∀ g : Aˣ, ∀ x ∈ V, conjugationHomeomorph g x ∈ V) ∧
      ∀ x ∈ V, ∃ (g : Aˣ) (z : C(s)), ‖(z : A)‖ < ε ∧
        conjugationHomeomorph g x = s + (z : A) := by
  let : IsModuleTopology F A := isModuleTopologyOfFiniteDimensional
  let : CompleteSpace A := FiniteDimensional.complete F A
  obtain ⟨p, hp, S, hSS, hN, V, c, hV, hsV, hc, he, hroot⟩ :=
    semisimplePolynomialSelector F A finrank_pos s
  let char : A → Fin (finrank F A) → F := charpolyCoefficients F
  have hchar : Continuous char := continuous_charpolyCoefficients
  let D : Set A := char ⁻¹' V
  have hD : IsClopen D := hV.preimage hchar
  let r (x : A) : A := aeval x (coefficientRootPolynomial (c (char x)))
  have hrcomm (x : A) : Commute x (r x) := commute_aeval_self x _
  have hrs : r s = s := by
    rw [show r s = S from he]
    have hcomm : Commute s S := he ▸ hrcomm s
    have hdiff : (Algebra.lmul F A (s - S)).IsSemisimple := by
      rw [map_sub]
      exact Module.End.IsSemisimple.sub_of_commute (hcomm.map (Algebra.lmul F A)) hs hSS
    symm
    apply sub_eq_zero.mp
    apply Algebra.lmul_injective (R := F)
    rw [map_zero]
    exact Module.End.eq_zero_of_isNilpotent_isSemisimple (hN.map (Algebra.lmul F A)) hdiff
  have hr : ContinuousOn r D := by
    have hcx : ContinuousOn (fun x => c (char x)) D :=
      hc.comp hchar.continuousOn fun _ h => h
    simp only [r, coefficientRootPolynomial, map_sum, map_mul, map_pow, aeval_C, aeval_X,
      ← Algebra.smul_def]
    exact continuousOn_finsetSum _ fun i _ =>
      ((continuous_apply i).comp_continuousOn hcx).smul (continuousOn_id.pow _)
  have hrconj (g : Aˣ) (x : A) :
      r (conjugationHomeomorph g x) = conjugationHomeomorph g (r x) := by
    change aeval (conjugationHomeomorph g x) (coefficientRootPolynomial
      (c (charpolyCoefficients F (conjugationHomeomorph g x)))) = conjugationHomeomorph g (r x)
    rw [charpolyCoefficients_conjugation]
    exact aeval_algHom_apply (conjugationAlg (F := F) g).toAlgHom x _
  have hsroot : aeval s p = 0 := by
    rw [← hrs]
    exact hroot s hsV
  let rootMap : D → {x : A | aeval x p = 0} := fun x => ⟨r x.val, hroot x.val x.property⟩
  have hrootMap : Continuous rootMap := hr.domRestrict.subtype_mk _
  let O := conjugationSaturation ({s} : Set A)
  let Ω : Set A := Subtype.val ''
    (rootMap ⁻¹' ((Subtype.val : {x : A | aeval x p = 0} → A) ⁻¹' O))
  have hΩD := (separableRootOrbitClopen F A Units.isOpen p hp s hsroot).preimage hrootMap
  have hΩ : IsClopen Ω :=
    ⟨hD.1.isClosedMap_subtype_val _ hΩD.1, hD.2.isOpenMap_subtype_val _ hΩD.2⟩
  have hΩmem (x : A) : x ∈ Ω ↔ x ∈ D ∧ r x ∈ O := by
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x, hx⟩, hy, rfl⟩
  let : IsSemisimpleRing (C(s)) := isSemisimpleRing_centralizer_of_isSemisimple hs
  obtain ⟨K, hK, hKconj⟩ := exists_isCompact_conj_of_integral F (C(s))
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (continuous_subtype_val : Continuous ((↑) : C(s) → A)).continuousOn
  obtain ⟨t, ht, htε⟩ := NormedField.exists_norm_lt F
    (show 0 < ε / max B 1 by positivity)
  have htne : t ≠ 0 := norm_pos_iff.mp ht
  have hsmall (z : C(s)) (hz : z ∈ K) : ‖t • (z : A)‖ < ε := by
    rw [norm_smul]
    calc
      ‖t‖ * ‖(z : A)‖ ≤ ‖t‖ * max B 1 :=
        mul_le_mul_of_nonneg_left ((hB z hz).trans (le_max_left _ _)) ht.le
      _ < ε := (lt_div_iff₀ (lt_of_lt_of_le zero_lt_one (le_max_right B 1))).mp htε
  let q (x : A) := char (t⁻¹ • (x - r x))
  have hq : ContinuousOn q Ω := hchar.comp_continuousOn
    ((continuousOn_id.sub (hr.mono fun x hx => ((hΩmem x).mp hx).1)).const_smul _)
  let W : Set Ω := ⋂ i, (fun x : Ω => q x.val i) ⁻¹' Metric.closedBall 0 1
  have hW : IsClopen W := isClopen_iInter_of_finite fun i =>
    (IsUltrametricDist.isClopen_closedBall 0 one_ne_zero).preimage
      ((continuous_apply i).comp hq.domRestrict)
  have hmem (x : A) : x ∈ Subtype.val '' W ↔ x ∈ Ω ∧ ∀ i, ‖q x i‖ ≤ 1 := by
    simp only [W, mem_image, mem_iInter, mem_preimage, Metric.mem_closedBall, dist_zero_right]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · rintro ⟨hx, hy⟩
      exact ⟨⟨x, hx⟩, hy, rfl⟩
  refine ⟨Subtype.val '' W, ⟨hΩ.1.isClosedMap_subtype_val _ hW.1,
    hΩ.2.isOpenMap_subtype_val _ hW.2⟩, ?_, ?_, ?_⟩
  · refine (hmem s).mpr ⟨(hΩmem s).mpr ⟨hsV, ?_⟩, fun i => ?_⟩
    · rw [hrs]
      exact subset_conjugationSaturation _ (mem_singleton s)
    · simp [q, hrs, char, charpolyCoefficients_zero]
  · intro g x hx
    obtain ⟨hxΩ, hqx⟩ := (hmem x).mp hx
    obtain ⟨hxD, hrx⟩ := (hΩmem x).mp hxΩ
    refine (hmem _).mpr ⟨(hΩmem _).mpr ⟨?_, ?_⟩, ?_⟩
    · change charpolyCoefficients F (conjugationHomeomorph g x) ∈ V
      rwa [charpolyCoefficients_conjugation]
    · rw [hrconj]
      obtain ⟨k, y, hy, hk⟩ := mem_conjugationSaturation_iff.mp hrx
      refine mem_conjugationSaturation_iff.mpr ⟨g * k, y, hy, ?_⟩
      change conjugationHomeomorph k y = r x at hk
      rw [← hk, ← conjugationHomeomorph_mul]
      rfl
    · have hqg : q (conjugationHomeomorph g x) = q x := by
        dsimp only [q, char]
        rw [hrconj, ← conjugationAlg_apply (F := F) g x,
          ← conjugationAlg_apply (F := F) g (r x), ← map_sub, ← map_smul,
          conjugationAlg_apply, charpolyCoefficients_conjugation]
      rwa [hqg]
  · intro x hx
    obtain ⟨hxΩ, hqx⟩ := (hmem x).mp hx
    obtain ⟨g, y, hy, hg⟩ := mem_conjugationSaturation_iff.mp ((hΩmem x).mp hxΩ).2
    rw [mem_singleton_iff.mp hy] at hg
    change conjugationHomeomorph g s = r x at hg
    let e := conjugationAlg (F := F) g⁻¹
    have he : e (r x) = s := by
      rw [conjugationAlg_apply, ← hg, ← conjugationHomeomorph_mul, inv_mul_cancel,
        conjugationHomeomorph_one]
    have hcxs : Commute s (e x - s) := by
      have h := (hrcomm x).symm.map e
      rw [he] at h
      exact h.sub_right (Commute.refl s)
    let z : C(s) :=
      ⟨e x - s, (Subalgebra.mem_centralizer_iff F).mpr fun a ha =>
        (mem_singleton_iff.mp ha).symm ▸ hcxs.eq⟩
    let a : C(s) := t⁻¹ • z
    have ha : (a : A) = e (t⁻¹ • (x - r x)) := by
      rw [map_smul, map_sub, he]
      rfl
    let P := (Algebra.lmul F A (a : A)).charpoly
    have hP : P.Monic := LinearMap.charpoly_monic _
    have hd : P.natDegree = finrank F A := LinearMap.charpoly_natDegree _
    have hcoeff : ∀ i, ‖P.coeff i‖ ≤ 1 := by
      intro i
      rcases lt_trichotomy i P.natDegree with hi | hi | hi
      · let j : Fin (finrank F A) := ⟨i, hd ▸ hi⟩
        change ‖charpolyCoefficients F (a : A) j‖ ≤ 1
        rw [ha, show e _ = conjugationHomeomorph g⁻¹ _ from rfl, charpolyCoefficients_conjugation]
        exact hqx j
      · rw [hi, hP.coeff_natDegree, norm_one]
      · rw [coeff_eq_zero_of_natDegree_lt hi, norm_zero]
        exact zero_le_one
    have haP : aeval a P = 0 := by
      apply Subtype.ext
      change (C(s)).val (aeval a P) = (C(s)).val 0
      rw [← aeval_algHom_apply (C(s)).val, map_zero]
      exact aeval_charpoly_lmul F (a : A)
    obtain ⟨k, hk⟩ := hKconj a P hP hcoeff haP
    let b := conjugationHomeomorph k a
    let K' : Aˣ := Units.map (C(s)).val.toMonoidHom k
    let d := conjugationAlg (F := F) K'
    have hd_s : d s = s := by
      change (k.val : A) * s * ((K'⁻¹ : Aˣ) : A) = s
      rw [← (Subalgebra.mem_centralizer_iff F |>.mp k.val.property s (mem_singleton s)),
        mul_assoc]
      change s * ((K' : A) * ((K'⁻¹ : Aˣ) : A)) = s
      rw [K'.mul_inv, mul_one]
    have hb : (b : A) = d (a : A) := rfl
    have heq : d (e x) = s + (t • b : C(s)) := by
      have h := congrArg (t • ·) hb
      rw [ha, ← map_smul, ← map_smul, smul_smul, mul_inv_cancel₀ htne, one_smul,
        map_sub, map_sub, he, hd_s] at h
      exact eq_add_of_sub_eq' h.symm
    exact ⟨K' * g⁻¹, t • b, hsmall b hk, by
      rw [conjugationHomeomorph_mul]
      exact heq⟩

end Langlands.HarmonicAnalysis.UnitConjugation
