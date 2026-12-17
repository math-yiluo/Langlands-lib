import Langlands.Endoscopy.GenericIntertwining.WeylProduct
import Langlands.Endoscopy.GenericIntertwining.JacquetContinuation
import Langlands.Endoscopy.GenericIntertwining.Equations
import Langlands.Representation.Whittaker.Transport

/-! # Iterating Weyl products and induction from larger Levi subgroups -/

noncomputable section
open MeasureTheory Filter Topology

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Langlands.Endoscopy.GenericIntertwining

open Refinement

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [SecondCountableTopology G] [MeasurableSpace G]
  {V : Type v} [AddCommGroup V] [Module ℂ V] {U : Subgroup G} {χ : U →* ℂˣ}

/-- A finite nonempty factorization. The two operator indices are the direct
Weyl integral and the ordered composite of induced inner operators. At a
split the right subtree uses the pullback of the final Whittaker functional
by the change of representatives. -/
inductive WeylReduction (χ : U →* ℂˣ) :
    {D E : Parabolic G} → (w : Lift D E) → (π : Representation ℂ D.M V) →
    (D.ind π).IntertwiningMap (E.ind (w.act π)) →
    (D.ind π).IntertwiningMap (E.ind (w.act π)) →
    Whittaker.functionals U χ (D.ind π) → Whittaker.functionals U χ (E.ind (w.act π)) →
    List ℂ → Type (max u v) where
  | inner {Q L N : Subgroup G} {P : OuterParabolic Q L N} (S T : Refinement P)
      (w : Lift S.ambientParabolic T.ambientParabolic) (hw : w.rep ∈ L)
      (π : Representation ℂ S.M V) (hs : IsSmooth π) (K : Subgroup L) [CompactSpace K]
      (hk : (⟨w.rep, hw⟩ : L) ∈ K) (hM : IsClosed (S.M : Set G))
      (hT : Jacquet.Localization.IsLimitOfCompactSubgroups T.N)
      [MeasurableSpace w.domain] [BorelSpace w.domain]
      [MeasurableSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) (⟨w.rep, hw⟩ : L))]
      [BorelSpace (WeylQuotient (S.N.subgroupOf L) (T.N.subgroupOf L) (⟨w.rep, hw⟩ : L))]
      (μ : Measure w.domain)
      (J : (S.inside (SmoothRep.of π hs)).representation.IntertwiningMap
        (T.inside (SmoothRep.pullback w.levi.symm (SmoothRep.of π hs))).representation)
      (R : (S.ambientParabolic.ind π).IntertwiningMap
        (T.ambientParabolic.ind (w.act π)))
      (hJ : ∀ φ : S.inside (SmoothRep.of π hs),
        HasWeylIntegral (S.innerRep (SmoothRep.of π hs)) (S.N.subgroupOf L)
        (T.N.subgroupOf L) (⟨w.rep, hw⟩ : L) (μ.map (S.weylQuotientEquiv T ⟨w.rep, hw⟩))
        φ.1.1 1 ((J φ).1.1 1))
      (hR : w.Realizes π μ R)
      (o : JacquetCell U) (ω : Module.Dual ℂ (S.inside (SmoothRep.of π hs)))
      (ω' : Module.Dual ℂ (T.inside (SmoothRep.pullback w.levi.symm (SmoothRep.of π hs))))
      (Ω : Whittaker.functionals U χ (S.ambientParabolic.ind π))
      (Ω' : Whittaker.functionals U χ (T.ambientParabolic.ind (w.act π)))
      (h : IsOuterJacquet (S := S) (A := SmoothRep.of π hs) o.long
        (χ.comp (Subgroup.inclusion o.le)) o.μ ω Ω.val)
      (h' : IsOuterJacquet (S := T) (A := SmoothRep.pullback w.levi.symm (SmoothRep.of π hs)) o.long
        (χ.comp (Subgroup.inclusion o.le)) o.μ ω' Ω'.val)
      (C : ℂ) (hC : ∀ φ, C * ω' (J φ) = ω φ) :
      WeylReduction χ w π R (induce J) Ω Ω' [C]
  | mul {D E F : Parabolic G} {a : Lift D E} {b : Lift E F} {w : Lift D F}
      (p : LiftProduct a b w) (π : Representation ℂ D.M V)
      (hM : IsClosed (D.M : Set G)) (hπ : IsSmooth π)
      (c : WeylProductCoordinates a b)
      [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
      (μ : Measure a.domain) (ν : Measure b.domain) (ξ : Measure w.domain)
      [SFinite μ] [SFinite ν] (hc : MeasurePreserving (c.chart w) (μ.prod ν) ξ)
      {J₁ R₁ : (D.ind π).IntertwiningMap (E.ind (a.act π))}
      {J₂ R₂ : (E.ind (a.act π)).IntertwiningMap (F.ind (b.act (a.act π)))}
      {J : (D.ind π).IntertwiningMap (F.ind (w.act π))}
      (h₁ : a.Realizes π μ J₁) (h₂ : b.Realizes (a.act π) ν J₂)
      (hw : w.Realizes π ξ J)
      {Ω : Whittaker.functionals U χ (D.ind π)}
      {Ω₁ : Whittaker.functionals U χ (E.ind (a.act π))}
      {Ω₂ : Whittaker.functionals U χ (F.ind (w.act π))}
      {A B : List ℂ}
      (left : WeylReduction χ a π J₁ R₁ Ω Ω₁ A)
      (right : WeylReduction χ b (a.act π) J₂ R₂ Ω₁
        (Whittaker.functionalsComap (F.map (p.align π)) Ω₂) B) :
      WeylReduction χ w π J ((F.map (p.align π)).comp (R₂.comp R₁)) Ω Ω₂ (A ++ B)

variable {D E : Parabolic G} {w : Lift D E} {π : Representation ℂ D.M V}
  {J R : (D.ind π).IntertwiningMap (E.ind (w.act π))}
  {Ω : Whittaker.functionals U χ (D.ind π)}
  {Ω' : Whittaker.functionals U χ (E.ind (w.act π))} {Cs : List ℂ}

/-- The full integral is the ordered product of the induced integrals.
The product of the inner coefficients acts on the final Whittaker value. -/
theorem WeylReduction.comparison (r : WeylReduction χ w π J R Ω Ω' Cs) :
    J = R ∧ ∀ f, Cs.prod * Ω'.val (J f) = Ω.val f := by
  induction r with
  | inner S T w hw π hs K hk hM hT μ J R hJ hR o ω ω' Ω Ω' h h' C hC =>
    have he := S.eq_induce_of_hasWeylIntegral T ⟨w.rep, hw⟩ hT
      (SmoothRep.of π hs) μ w.levi.symm K hk hM J R hJ hR
    refine ⟨he, fun f => ?_⟩
    rw [List.prod_singleton, he]
    exact localCoefficient_induce h h' J C hC f
  | mul p π hM hπ c μ ν ξ hc h₁ h₂ hw left right ih₁ ih₂ =>
    refine ⟨?_, fun f => ?_⟩
    · rw [p.eq_comp π c hM hπ hc h₁ h₂ hw, ih₁.1, ih₂.1]
    · rw [List.prod_append]
      exact p.coefficient_comp π c hM hπ hc h₁ h₂ hw _ _ _ _ _ ih₁.2 ih₂.2 f

/-- Existence of an iterated integral reduction with the prescribed
ordered list of inner coefficients. -/
def Lift.HasReduction (w : Lift D E) (π : Representation ℂ D.M V)
    (J : (D.ind π).IntertwiningMap (E.ind (w.act π)))
    (Ω : Whittaker.functionals U χ (D.ind π))
    (Ω' : Whittaker.functionals U χ (E.ind (w.act π))) (Cs : List ℂ) : Prop :=
  ∃ R, Nonempty (WeylReduction χ w π J R Ω Ω' Cs)

theorem Lift.HasReduction.coefficient (hr : w.HasReduction π J Ω Ω' Cs) (f : D.sections π) :
    Cs.prod * Ω'.val (J f) = Ω.val f := by
  obtain ⟨_, ⟨r⟩⟩ := hr
  exact r.comparison.2 f

variable {ι : Type*} {S : Set ℂ}

/-- Meromorphicity of the coefficient of a finite ordered list of steps. -/
theorem meromorphicOn_step_product (l : List ι) (C : ι → ℂ → ℂ)
    (hC : ∀ i ∈ l, MeromorphicOn (C i) S) :
    MeromorphicOn (fun z => (l.map (fun i => C i z)).prod) S := by
  induction l with
  | nil => exact MeromorphicOn.const 1
  | cons i l ih =>
    exact (hC i List.mem_cons_self).mul (ih fun j hj => hC j (List.mem_cons_of_mem _ hj))

/-- Reduction in the initial region supplies the coefficient and its
meromorphicity in the comparison used for specialization. -/
theorem Lift.comparison_of_reduction (w : Lift D E) (K : Subgroup G)
    (π : ℂ → Representation ℂ D.M V)
    (J R : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z))))
    (Ω : ∀ z, Whittaker.functionals U χ (D.ind (π z)))
    (Ωw : ∀ z, Whittaker.functionals U χ (E.ind (w.act (π z))))
    (l : List ι) (C : ι → ℂ → ℂ) (r : ℂ → ℂ) (s : ℂ) (hs : s ∈ S)
    (hr : ∀ᶠ z in 𝓝[≠] s, w.HasReduction (π z) (J z) (Ω z) (Ωw z)
      (l.map (fun i => C i z)))
    (hC : ∀ i ∈ l, MeromorphicOn (C i) S)
    (hJ : ∀ f : ∀ z, D.sections (π z), Flat D K π f →
      MeromorphicOn (fun z => (Ωw z).val (J z (f z))) S)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : D.sections (π z), J z f = r z • R z f)
    (hR : ∀ f : ∀ z, D.sections (π z), Flat D K π f →
      ContinuousAt (fun z => (Ωw z).val (R z (f z))) 0) :
    w.Comparison K π J R (fun z => (Ω z).val) Ωw
      (fun z => (l.map (fun i => C i z)).prod) r s S where
  start := hs
  coefficient := hr.mono fun _ h => h.coefficient
  meroC := meromorphicOn_step_product l C hC
  meroJ := hJ
  normalization := hn
  regular := hR

end Langlands.Endoscopy.GenericIntertwining
