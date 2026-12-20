import Langlands.Endoscopy.GenericIntertwining.ComponentModel
import Langlands.Endoscopy.GenericIntertwining.WeylProduct
import Langlands.Representation.Smooth.Contragredient.OpenRestriction

/-! # Restriction and projection of a Weyl integral -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.Component

open MeasureTheory Induction Aubert.General HarmonicAnalysis.SmoothWeakIntegral

universe g v w

variable {G : Type g} [Group G] [TopologicalSpace G] {H : Subgroup G}
    {D E : Parabolic G} (hN : D.N ≤ H) (hR : E.N ≤ H) (w : Lift D E) (hw : w.rep ∈ H)
    {V : Type v} [AddCommGroup V] [Module ℂ V] {W : Type w} [AddCommGroup W] [Module ℂ W]

/-- The left coset spaces for the full and restricted intertwining integrals. -/
def partQuotient (hN : D.N ≤ H) (hR : E.N ≤ H) (w : Lift D E) (hw : w.rep ∈ H) :
    w.domain ≃ₜ (partLift hN hR w hw).domain := by
  let e := subgroupOfContinuousEquiv hR
  exact splitQuotientProjectionHomeomorph e.symm.toMonoidHom e.toMonoidHom
    e.symm_apply_apply ((movedRadical D.N w.rep).subgroupOf E.N)
    (fun y hy => by
      have h : y = 1 := e.symm.injective ((show e.symm y = 1 from hy).trans (map_one e.symm).symm)
      rw [h]
      exact Subgroup.one_mem _)
    e.symm.continuous e.continuous

theorem partQuotient_mk (y : E.N) :
    partQuotient hN hR w hw (Quotient.mk _ y) =
      Quotient.mk _ ((subgroupOfContinuousEquiv hR).symm y) := rfl

theorem partQuotient_symm_mk (y : (part hR).N) :
    (partQuotient hN hR w hw).symm (Quotient.mk _ y) =
      Quotient.mk _ (subgroupOfContinuousEquiv hR y) := rfl

/-- The same intersection viewed in the opposite order. -/
def leviSwap (hN : D.N ≤ H) : (part hN).M ≃ₜ* H.subgroupOf D.M where
  toFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  invFun x := ⟨⟨x.val.val,x.property⟩,x.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _).subtype_mk _

variable (ho : IsOpen (H : Set G))
    {π : Representation ℂ D.M V} {σ : Representation ℂ (part hN).M W}

include ho in
/-- Restriction to the open Levi intersection preserves all smooth dual tests. -/
theorem restrict_integral [IsTopologicalGroup G] {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → V} {v : V}
    (hi : HasIntegral π μ f v) : HasIntegral (leviPart hN π) μ f v := by
  let K : OpenSubgroup D.M := ⟨H.subgroupOf D.M, ho.preimage continuous_subtype_val⟩
  apply (hasIntegral_comp_continuousMulEquiv_iff (π.comp K.toSubgroup.subtype)
    (leviSwap hN) μ f v).mpr
  intro ℓ
  exact hi ((smoothContragredientRestrictOpenEquiv π K).symm ℓ)

section

variable [LocallyCompactSpace G] [NonarchimedeanGroup G] [LocallyCompactSpace H]
    [MeasurableSpace w.domain] [BorelSpace w.domain]
    [MeasurableSpace (partLift hN hR w hw).domain] [BorelSpace (partLift hN hR w hw).domain]
    {μ : Measure w.domain} {J : (D.ind π).IntertwiningMap (E.ind (w.act π))}

/-- Project the value of the full integral. The measure is the pushforward
under the actual left quotient identification. -/
theorem project_weyl_integral (T : (leviPart hN π).IntertwiningMap σ)
    (hJ : w.Realizes π μ J) (f : D.sections π) (x : H) :
    HasWeylIntegral σ (part hN).N (part hR).N (partLift hN hR w hw).rep
      (μ.map (partQuotient hN hR w hw)) ((part hN).eval σ (project hN ho T f)) x
      ((part hR).eval ((partLift hN hR w hw).act σ)
        (project hR ho (moved hN hR w hw T) (J f)) x) := by
  obtain ⟨F,hF,hi⟩ := hJ f x.val
  let e := partQuotient hN hR w hw
  refine ⟨fun y => T (F (e.symm y)), ?_, ?_⟩
  · intro y
    change T (F ((partQuotient hN hR w hw).symm (Quotient.mk _ y))) = _
    rw [partQuotient_symm_mk, hF]
    rfl
  · apply (hasIntegral_map_equiv_iff (ρ := σ) e.toMeasurableEquiv μ _ _).mpr
    change HasIntegral σ μ (fun y => T (F (e.symm (e y)))) _
    simp only [Homeomorph.symm_apply_apply]
    exact (restrict_integral hN ho hi).map T

open Plancherel.StandardIntertwining

variable {ν : Measure (partLift hN hR w hw).domain}
    (hm : MeasurePreserving (partQuotient hN hR w hw) μ ν)
    (hM : IsClosed (D.M : Set G)) (hJ : w.Realizes π μ J)

include hm hM hJ in
/-- The projection of the full operator equals the connected operator applied
to the projected section, wherever the two Weyl integrals represent the operators. -/
theorem project_weyl (T : (leviPart hN π).IntertwiningMap σ) (hs : IsSmooth σ)
    {J' : ((part hN).ind σ).IntertwiningMap ((part hR).ind ((partLift hN hR w hw).act σ))}
    (hJ' : (partLift hN hR w hw).Realizes σ ν J') (f : D.sections π) :
    project hR ho (moved hN hR w hw T) (J f) = J' (project hN ho T f) := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  have hi := project_weyl_integral hN hR w hw ho T hJ f x
  rw [hm.map_eq] at hi
  obtain ⟨F,hF,hI⟩ := hi
  have hc : IsClosed ((part hN).M : Set H) := hM.preimage continuous_subtype_val
  exact hI.unique (compactCofinal hc) hs
    ((hasWeylIntegral_iff_of_formula F hF).mp (hJ' (project hN ho T f) x))

include hm hM hJ in
/-- Assemble the local coefficient identity from connected identities with the
same coefficient, after expanding both Jacquet functionals by projection. -/
theorem coefficient_sum {ι : Type*} [Fintype ι] {σ : ι → Representation ℂ (part hN).M W}
    (T : ∀ i, (leviPart hN π).IntertwiningMap (σ i)) (hs : ∀ i, IsSmooth (σ i))
    {J' : ∀ i, ((part hN).ind (σ i)).IntertwiningMap
      ((part hR).ind ((partLift hN hR w hw).act (σ i)))}
    (hJ' : ∀ i, (partLift hN hR w hw).Realizes (σ i) ν (J' i))
    {Ω : Module.Dual ℂ (D.sections π)} {Λ : Module.Dual ℂ (E.sections (w.act π))}
    {Ω' : ∀ i, Module.Dual ℂ ((part hN).sections (σ i))}
    {Λ' : ∀ i, Module.Dual ℂ ((part hR).sections ((partLift hN hR w hw).act (σ i)))}
    (hΩ : ∀ f, Ω f = ∑ i, Ω' i (project hN ho (T i) f))
    (hΛ : ∀ g, Λ g = ∑ i, Λ' i (project hR ho (moved hN hR w hw (T i)) g))
    {C : ℂ} (he : ∀ i f, C * Λ' i (J' i f) = Ω' i f) (f : D.sections π) :
    C * Λ (J f) = Ω f := by
  rw [hΛ, hΩ, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [project_weyl hN hR w hw ho hm hM hJ (T i) (hs i) (hJ' i)]
  exact he i _

end

end Langlands.Endoscopy.GenericIntertwining.Component
