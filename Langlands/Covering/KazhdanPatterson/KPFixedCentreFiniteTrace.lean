import Langlands.Covering.KazhdanPatterson.KPFixedCentreProductTrace

/-! # Finite changes of local factors in a global trace -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Hecke Hecke.HeckeAlgebra
open Analysis.OperatorIdeals TraceFormula.RestrictedTensor
open scoped CompactlySupported RestrictedProduct Classical

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H] [TopologicalSpace H]
  {p : (Πʳ i, [G i, K i]) →* H} [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} {t s : KPTraceCentralTest Γ} {f f' : ∀ i, G i → ℂ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {R : H →* (E →L[ℂ] E)} {dg : Measure H} {v : ℂ}

/-- A trace-class realization of the factors, with central character and central measure
fixed by a reference test. -/
def HasKPTraceValue (p : (Πʳ i, [G i, K i]) →* H) (t : KPTraceCentralTest Γ)
    (R : H →* (E →L[ℂ] E)) (dg : Measure H) (f : ∀ i, G i → ℂ) (v : ℂ) : Prop :=
  ∃ (s : KPTraceCentralTest Γ) (S : E →L[ℂ] E), t.ω = s.ω ∧ t.μ = s.μ ∧
    HasKPTestProduct p s.full f ∧ (∀ y, S y = ∫ g, s.cut g • R g y ∂dg) ∧
    IsTraceClass S ∧ operatorTrace S = v

/-- A one-place replacement law uniform in all other factors. -/
def IsKPTraceChange (p : (Πʳ i, [G i, K i]) →* H) (t : KPTraceCentralTest Γ)
    (R : H →* (E →L[ℂ] E)) (dg : Measure H) (i : ι) (a b : G i → ℂ) (c : ℂ) : Prop :=
  ∀ ⦃f f' : ∀ k, G k → ℂ⦄ ⦃v : ℂ⦄, f i = a → f' i = b → (∀ k, k ≠ i → f' k = f k) →
    HasKPTraceValue p t R dg f v → HasKPTraceValue p t R dg f' (c * v)

omit [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [BorelSpace H] [∀ i, TopologicalSpace (G i)] in
theorem HasKPTraceValue.finite (h : HasKPTraceValue p t R dg f v) (D : Finset ι) (c : ι → ℂ)
    (hoff : ∀ k ∉ D, f' k = f k)
    (hon : ∀ i ∈ D, IsKPTraceChange p t R dg i (f i) (f' i) (c i)) :
    HasKPTraceValue p t R dg f' ((∏ i ∈ D, c i) * v) := by
  induction D using Finset.induction_on generalizing f' with
  | empty =>
    have he : f' = f := funext fun k => hoff k (Finset.notMem_empty k)
    rwa [he, Finset.prod_empty, one_mul]
  | @insert i D hi ih =>
    let F := Function.update f' i (f i)
    have he (k : ι) (hk : k ≠ i) : F k = f' k := Function.update_of_ne hk _ _
    have hF : HasKPTraceValue p t R dg F ((∏ k ∈ D, c k) * v) := by
      apply ih
      · intro k hk
        by_cases hki : k = i
        · subst k
          exact Function.update_self _ _ _
        · exact (he k hki).trans (hoff k (by simp [hk, hki]))
      · intro k hk
        rw [he k (fun e => hi (e ▸ hk))]
        exact hon k (Finset.mem_insert_of_mem hk)
    rw [Finset.prod_insert hi, mul_assoc]
    exact hon i (Finset.mem_insert_self _ _) (Function.update_self _ _ _) rfl
      (fun k hk => (he k hk).symm) hF

variable [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center H))]
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (hc : ∀ y, Continuous fun g => R g y)
  (hΓ : ∀ z : Subgroup.center H, z.val ∈ Γ → ∀ y, R z.val y = y)
  (hsur : Function.Surjective p)

include hc hΓ hsur in
omit [∀ i, TopologicalSpace (G i)] in
theorem HasKPTraceValue.realized (h : HasKPTraceValue p t R dg f v)
    (hs : HasKPTestProduct p s.full f) (hω : t.ω = s.ω) (hm : t.μ = s.μ)
    (S : E →L[ℂ] E) (hS : ∀ y, S y = ∫ g, s.cut g • R g y ∂dg) :
    IsTraceClass S ∧ operatorTrace S = v := by
  obtain ⟨u,T,hu,hm',hf,hT,ht,hv⟩ := h
  have : u.μ.IsHaarMeasure := hm' ▸ (inferInstance : t.μ.IsHaarMeasure)
  let r : Representation ℂ H E :=
    { toFun g := (R g).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro x y; rw [map_mul]; rfl }
  have he : T = S := by
    ext y
    rw [hT, hS]
    exact u.integral_cut_eq_of_full_eq r (fun g => (R g).continuous) hc hΓ dg s
      (hu.symm.trans hω) (hm'.symm.trans hm) (hf.unique hsur hs) y
  exact he ▸ And.intro ht hv

variable (hp : Continuous p) (hn : ∀ g y, ‖R g y‖ = ‖y‖)
  (i : ι) [IsTopologicalGroup (G i)] [T2Space (G i)] [LocallyCompactSpace (G i)]
  [SecondCountableTopology (G i)] [MeasurableSpace (G i)] [BorelSpace (G i)]
  [TotallyDisconnectedSpace (G i)] (μ : Measure (G i)) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
  (ν : Measure (Subgroup.center (G i))) [IsFiniteMeasureOnCompacts ν]
  (ω : Subgroup.center (G i) →* ℂˣ) (hω : Continuous ω)
  (J : OpenSubgroup (G i)) (hJ : IsCompact (J : Set (G i)))

include hc hΓ hsur hp hn hω in
theorem isKPTraceChange_corner {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (G i) V} (hρ : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (hsep : OccurrencesSeparate R (p.comp (RestrictedProduct.mulSingleMonoidHom K i)) ρ)
    (a : Corner μ J hJ) :
    IsKPTraceChange p t R dg i (kpFullLevel μ ν ω J hJ)
      (centerAverage ν ω (Character.cornerTestFunction μ J hJ a))
      (Character.distribution μ ρ hρ (Character.cornerTestFunction μ J hJ a) /
        (Module.finrank ℂ (fixedVectors ρ J.toSubgroup) : ℂ)) := by
  rintro f f' v h0 h1 hoff ⟨u,T,hu,hm,hf,hT,ht,rfl⟩
  have : u.μ.IsHaarMeasure := hm ▸ (inferInstance : t.μ.IsHaarMeasure)
  let w := Character.cornerTestFunction μ J hJ a
  let b : C_c(G i, ℂ) := ⟨⟨w, w.continuous⟩, w.hasCompactSupport⟩
  let s := u.translate μ (kpTestInsertion hp i) b
  let S := kpInsertedOperator hp i μ J hJ R hn hc a ∘L T
  have hs : HasKPTestProduct p s.full f' := by
    refine hf.translate hp i μ b hoff (fun g => ?_)
    rw [h1, h0]
    exact kpFullLevel_replace μ ν ω hω J hJ w (Corner.rightInvariant μ J hJ a) g
  have hS (y : E) : S y = ∫ g, s.cut g • R g y ∂dg := by
    unfold S s
    rw [ContinuousLinearMap.comp_apply, hT, KPTraceCentralTest.translate_action _ _ _ _ dg R hc]
    rfl
  obtain ⟨htr, he⟩ := hf.level_trace hp i μ ν ω hω J hJ R hn hc hΓ dg T hT hsur h0 hρ hi
    hsep ht a hoff h1 hs rfl rfl S hS
  refine ⟨s,S,hu,hm,hs,hS,htr,?_⟩
  rw [he, kpLevelWeight, div_mul_eq_mul_div, mul_div_assoc]

end Langlands.KazhdanPatterson
