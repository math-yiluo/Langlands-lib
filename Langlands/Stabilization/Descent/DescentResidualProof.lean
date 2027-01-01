import Langlands.Stabilization.Descent.DescentResidual
import Langlands.Stabilization.Descent.ExceptionalParametersProof
import Langlands.Stabilization.Descent.ParameterLocalizationProof

/-! # Detecting a nonzero exceptional difference in either direction -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.Descent

open Global GeometricCoefficients GeometricCoefficients.System.Parameters DescentResidual

universe u

theorem descentResidual : DescentResidualStatement.{u} := by
  intro F _ _ V S P j h
  obtain ⟨ha, he, _, hinner⟩ := parameterLocalization F V S P h.rational h.endoscopic
  have off (x) (hx : x ∉ (P.data j).exceptional) :
      P.AE j x = (P.data j).invariant x := by
    by_cases hq : (S.input j).X.QuasiSplitInner
    · exact congrFun (hinner ⟨j, hq⟩) x
    exact h.away hq x hx
  have class_eq {x} {O Q : (S.input j).Class} (ho : x ∈ (P.data j).fibre O)
      (hq : x ∈ (P.data j).fibre Q) : O = Q :=
    (P.data j).chiV_injective (Eq.trans (Eq.symm ho) hq)
  have single (x) (hx : x ∈ (P.data j).exceptional) (O)
      (ho : x ∈ (P.data j).fibre O) :
      O ∈ classes P j ∧ (P.data j).fibre O = {x} ∧
        S.AE j O = P.AE j x ∧ (S.input j).invariant O = (P.data j).invariant x := by
    obtain ⟨hlocal, rigid⟩ := h.centre.rigid x hx
    have e : (P.data j).loc x = (P.data j).chiV O := ho
    have hs : (P.data j).fibre O = {x} := by
      ext y
      exact ⟨fun hy => rigid y (Eq.trans hy e.symm),
        fun hy => (Set.mem_singleton_iff.mp hy).symm ▸ ho⟩
    refine ⟨show (P.data j).chiV O ∈ (P.data j).exceptionalV from e ▸ hlocal, hs, ?_, ?_⟩
    · rw [← (he j O).2, hs, finsum_mem_singleton]
    · rw [← (ha j O).2, hs, finsum_mem_singleton]
  have realize (x) (hx : x ∈ (P.data j).exceptional) : ∃ O, x ∈ (P.data j).fibre O :=
    (h.centre hx.1).2.2.2.2 x hx
  have defect (O) : S.AE j O ≠ (S.input j).invariant O ↔
      ∃ x ∈ (P.data j).exceptional, x ∈ (P.data j).fibre O ∧
        P.AE j x ≠ (P.data j).invariant x := by
    constructor
    · intro hne
      by_contra hn
      apply hne
      refine (he j O).2.symm.trans ((finsum_mem_congr rfl ?_).trans (ha j O).2)
      intro x hx
      by_cases hex : x ∈ (P.data j).exceptional
      · exact Classical.byContradiction fun ne => hn ⟨x, hex, hx, ne⟩
      exact off x hex
    · rintro ⟨x, hx, ho, ne⟩
      obtain ⟨_, _, h₁, h₂⟩ := single x hx O ho
      rwa [h₁, h₂]
  refine ⟨h.centre.finite.2.preimage (P.data j).chiV_injective.injOn, ?_, ?_, defect, ?_⟩
  · intro O ho
    by_contra ne
    obtain ⟨x, hx, hO, _⟩ := (defect O).mp ne
    exact ho (single x hx O hO).1
  · intro x hx
    obtain ⟨O, ho⟩ := realize x hx
    refine ⟨O, single x hx O ho, fun Q hq => class_eq ?_ ho⟩
    rw [hq.2.1]
    exact Set.mem_singleton _
  · constructor
    · intro hon x
      by_cases hx : x ∈ (P.data j).exceptional
      · obtain ⟨O, ho⟩ := realize x hx
        obtain ⟨hc, _, h₁, h₂⟩ := single x hx O ho
        exact h₁.symm.trans ((hon O hc).trans h₂)
      exact off x hx
    · intro hall O _
      by_contra ne
      obtain ⟨x, _, _, hn⟩ := (defect O).mp ne
      exact hn (hall x)

end Langlands.Stabilization.Descent
