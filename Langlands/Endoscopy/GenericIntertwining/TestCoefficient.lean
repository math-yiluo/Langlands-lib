import Langlands.Endoscopy.GenericIntertwining.TestJacquet
import Langlands.Representation.Whittaker.Transport

/-! # Comparing the local coefficient on a compact open outer test -/

noncomputable section

open MeasureTheory Topology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [SecondCountableTopology G] [MeasurableSpace G]
  {Q L U V : Subgroup G} {D : OuterParabolic Q L U} {χ : V →* ℂˣ}
  {E : Type v} [AddCommGroup E] [Module ℂ E]

/-- The outer Jacquet coordinates give an open chart on the parabolic quotient. -/
def JacquetCell.IsOpenChart (o : JacquetCell V) (Q : Subgroup G) : Prop :=
  IsOpenEmbedding (fun y : o.domain => Induction.quotientMap Q (o.long⁻¹ * (y : G)))

omit [TopologicalSpace G] [LocallyCompactSpace G] [NonarchimedeanGroup G]
  [SecondCountableTopology G] [MeasurableSpace G] in
private theorem equal_on_line {π : Representation ℂ G E}
    (h : Module.finrank ℂ (Whittaker.functionals V χ π) = 1)
    (Λ Λ' : Whittaker.functionals V χ π) (f : E)
    (hf : Λ.val f ≠ 0) (he : Λ'.val f = Λ.val f) : Λ' = Λ := by
  have hΛ : Λ ≠ 0 := fun hzero => hf (by rw [hzero]; rfl)
  obtain ⟨r, hr⟩ := (finrank_eq_one_iff_of_nonzero' Λ hΛ).mp h Λ'
  have hv : r * Λ.val f = Λ.val f := (congrArg (fun a => a.val f) hr).trans he
  have hr1 : r = 1 := mul_right_cancel₀ hf (hv.trans (one_mul _).symm)
  rw [← hr, hr1, one_smul]

namespace Refinement

section Induced

variable {S T : Refinement D} {A : SmoothRep.{0,u,v} ℂ S.M} {B : SmoothRep.{0,u,v} ℂ T.M}
  {o : JacquetCell V} {Ω : S.inside A →ₗ[ℂ] ℂ} {Ω' : T.inside B →ₗ[ℂ] ℂ}
  {Λ : Whittaker.functionals V χ (S.direct A).representation}
  {Λ' : Whittaker.functionals V χ (T.direct B).representation}

/-- A single nonzero inner value suffices. Take the test small enough for
both continued formulas and use uniqueness only on the source. -/
theorem localCoefficient_test [BorelSpace G] [LocallyCompactSpace o.domain]
    (hx : o.IsOpenChart Q) (h : S.IsTestJacquet A o Ω Λ.val)
    (h' : T.IsTestJacquet B o Ω' Λ'.val)
    (hd : Module.finrank ℂ (Whittaker.functionals V χ (S.direct A).representation) = 1)
    (J : (S.inside A).representation.IntertwiningMap (T.inside B).representation)
    (C : ℂ) (φ : S.inside A) (hφ : Ω φ ≠ 0) (hC : C * Ω' (J φ) = Ω φ)
    (f : S.direct A) : C * Λ'.val (induce J f) = Λ.val f := by
  obtain ⟨O, hO, he⟩ := h
  obtain ⟨P, hP, he'⟩ := h'
  obtain ⟨W, hc, hW, g, hg⟩ := exists_outerTest S A φ hx (Filter.inter_mem hO hP)
  have h₁ := he W hc (fun y hy => (hW hy).1) φ g hg
  have h₂ := he' W hc (fun y hy => (hW hy).2) (J φ) (induce J g) (hg.induce J)
  have := o.haar
  have hr : 0 < o.μ.real (W : Set o.domain) := ENNReal.toReal_pos
    (W.isOpen.measure_pos o.μ ⟨1, W.one_mem⟩).ne' hc.measure_lt_top.ne
  have hn : Λ.val g ≠ 0 := h₁.symm ▸ mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hφ
  have heq : C • Whittaker.functionalsComap (induce J) Λ' = Λ := by
    apply equal_on_line hd Λ _ g hn
    change C * Λ'.val (induce J g) = Λ.val g
    rw [h₁, h₂, mul_left_comm, hC]
  exact congrArg (fun a => a.val f) heq

end Induced

section Comparison

variable (S : Refinement D) (o : JacquetCell V) (T : Refinement D) (w : Lift S.ambientParabolic T.ambientParabolic)
  (hw : w.rep ∈ L) (π : Representation ℂ S.M E) (hπ : IsSmooth π)

local notation "wL" => (Subtype.mk w.rep hw : L)
local notation "σ" => SmoothRep.of π hπ
local notation "τ" => SmoothRep.pullback w.levi.symm σ
local notation "qG" => WeylQuotient S.N T.N w.rep
local notation "qL" => WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) wL

/-- At a parameter of convergence of the Weyl integrals the test comparison
applies to the actual ambient operator, with no outer Jacquet integral at
this parameter. -/
theorem coefficient_of_test [BorelSpace G] [LocallyCompactSpace o.domain] [MeasurableSpace qG] [BorelSpace qG]
    [MeasurableSpace qL] [BorelSpace qL]
    (μ : Measure qG) (K : Subgroup L) [CompactSpace K] (hk : wL ∈ K)
    (hM : IsClosed (S.M : Set G)) (hT : Jacquet.Localization.IsLimitOfCompactSubgroups T.N)
    (J : (S.inside σ).representation.IntertwiningMap (T.inside τ).representation)
    (R : (S.ambientParabolic.ind π).IntertwiningMap (T.ambientParabolic.ind (w.act π)))
    (hJ : ∀ φ : S.inside σ, HasWeylIntegral (S.innerRep σ) (S.N.subgroupOf L)
      (T.N.subgroupOf L) wL (μ.map (S.weylQuotientEquiv T wL)) φ.1.1 1 ((J φ).1.1 1))
    (hR : ∀ (f : S.ambientParabolic.sections π) (x : G),
      HasWeylIntegral π S.N T.N w.rep μ (S.ambientParabolic.eval π f) x
        (T.ambientParabolic.eval (w.act π) (R f) x))
    (Ω : S.inside σ →ₗ[ℂ] ℂ) (Ω' : T.inside τ →ₗ[ℂ] ℂ)
    (Λ : Whittaker.functionals V χ (S.ambientParabolic.ind π))
    (Λ' : Whittaker.functionals V χ (T.ambientParabolic.ind (w.act π)))
    (hx : o.IsOpenChart Q) (h : S.IsTestJacquet σ o Ω Λ.val)
    (h' : T.IsTestJacquet τ o Ω' Λ'.val)
    (hd : Module.finrank ℂ (Whittaker.functionals V χ (S.ambientParabolic.ind π)) = 1)
    (C : ℂ) (φ : S.inside σ) (hφ : Ω φ ≠ 0) (hC : C * Ω' (J φ) = Ω φ)
    (f : S.ambientParabolic.sections π) : C * Λ'.val (R f) = Λ.val f := by
  have he := S.eq_induce_of_hasWeylIntegral T wL hT σ μ w.levi.symm K hk hM J R hJ hR
  have hv : R f = induce J f := congrArg (fun F => F f) he
  rw [hv]
  exact localCoefficient_test (A := σ) (B := τ) (Λ := Λ) (Λ' := Λ') hx h h' hd J C φ hφ hC f

end Comparison

end Refinement
end Langlands.Endoscopy.GenericIntertwining
