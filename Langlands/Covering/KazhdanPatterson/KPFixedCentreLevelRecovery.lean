import Langlands.Covering.KazhdanPatterson.KPFixedCentreFiniteTrace

/-! # Recovering the level operator from a trace-class insertion -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Hecke Hecke.HeckeAlgebra
open Analysis.OperatorIdeals TraceFormula.RestrictedTensor
open scoped CompactlySupported RestrictedProduct Classical
section Level
variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {A : Type*} [Ring A] [Algebra ℂ A]

/-- A nonzero local action generates the entire matrix algebra as a two-sided
ideal. Thus trace class after insertion implies trace class on the level. -/
theorem IsKPLevelAction.recover {P : A →ₐ[ℂ] Module.End ℂ V} {L : A → E →L[ℂ] E}
    (h : IsKPLevelAction P L) (hp : Function.Surjective P)
    (T : E →L[ℂ] E) (hu : L 1 ∘L T = T) (hc : ∀ a, T ∘L L a = L a ∘L T)
    (a : A) (ha : P a ≠ 0) (ht : IsTraceClass (L a ∘L T)) : IsTraceClass T := by
  classical
  let b := Module.finBasis ℂ V
  obtain ⟨v,hv⟩ : ∃ v, P a v ≠ 0 := by
    by_contra! hn
    exact ha (LinearMap.ext hn)
  obtain ⟨j,hj⟩ : ∃ j, b.coord j (P a v) ≠ 0 := by
    by_contra! hn
    apply hv
    rw [← b.sum_repr (P a v)]
    exact Finset.sum_eq_zero fun i _ => by rw [← Module.Basis.coord_apply, hn, zero_smul]
  let φ := (b.coord j (P a v))⁻¹ • b.coord j
  have hφ : φ (P a v) = 1 := inv_mul_cancel₀ hj
  choose x hx using fun i => hp (φ.smulRight (b i))
  choose y hy using fun i => hp ((b.coord i).smulRight v)
  let z := fun i => x i * a * y i
  have hz : P (∑ i, z i) = 1 := by
    rw [map_sum]
    ext w
    rw [LinearMap.sum_apply]
    simp only [z, map_mul, hx, hy, Module.End.mul_apply, LinearMap.smulRight_apply,
      map_smul, hφ, one_smul, Module.Basis.coord_apply]
    exact b.sum_repr w
  have he : L 1 = L (∑ i, z i) := by
    have ht' := h.ker (1 - ∑ i, z i) (by rw [map_sub,map_one,hz,sub_self])
    calc
      _ = L ((1 - ∑ i, z i) + ∑ i, z i) := by rw [sub_add_cancel]
      _ = _ := by rw [h.add,ht',zero_add]
  have hs (s : Finset (Fin (Module.finrank ℂ V))) : IsTraceClass (L (∑ i ∈ s, z i) ∘L T) := by
    induction s using Finset.induction_on with
    | empty => rw [Finset.sum_empty,h.ker _ (map_zero P),ContinuousLinearMap.zero_comp]; exact isTraceClass_zero
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,h.add,ContinuousLinearMap.add_comp]
      refine isTraceClass_add _ _ ?_ ih
      unfold z
      rw [h.mul,h.mul,ContinuousLinearMap.comp_assoc,← hc,← ContinuousLinearMap.comp_assoc,
        ContinuousLinearMap.comp_assoc (L (x i)) (L a) T]
      exact (operatorTrace_comp_comm _ _ (operatorTrace_comp_comm (L (x i)) _ ht).1).2.1
  exact hu ▸ (he.symm ▸ hs Finset.univ : IsTraceClass (L 1 ∘L T))

end Level

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H] [TopologicalSpace H]
  {p : (Πʳ i, [G i, K i]) →* H} [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} {t s : KPTraceCentralTest Γ} {f f' : ∀ i, G i → ℂ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- Realization of a restricted product by a bounded cutoff integral with
specified central data. No trace-class hypothesis is imposed. -/
def HasKPBoundedProduct (p : (Πʳ i, [G i, K i]) →* H) (t : KPTraceCentralTest Γ)
    (R : H →* (E →L[ℂ] E)) (dg : Measure H) (f : ∀ i, G i → ℂ) : Prop :=
  ∃ (s : KPTraceCentralTest Γ) (S : E →L[ℂ] E), t.ω = s.ω ∧ t.μ = s.μ ∧
    HasKPTestProduct p s.full f ∧ (∀ y, S y = ∫ g, s.cut g • R g y ∂dg)

variable
  (hp : Continuous p) (i : ι) [IsTopologicalGroup (G i)] [T2Space (G i)]
  [LocallyCompactSpace (G i)] [SecondCountableTopology (G i)]
  [MeasurableSpace (G i)] [BorelSpace (G i)]
  (μ : Measure (G i)) [μ.IsHaarMeasure] (ν : Measure (Subgroup.center (G i)))
  [IsFiniteMeasureOnCompacts ν] (ω : Subgroup.center (G i) →* ℂˣ) (hω : Continuous ω)

variable [μ.IsMulRightInvariant]
  (J : OpenSubgroup (G i)) (hJ : IsCompact (J : Set (G i)))
  (R : H →* (E →L[ℂ] E)) (hn : ∀ g y, ‖R g y‖ = ‖y‖) (hc : ∀ y, Continuous fun g => R g y)
variable [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center H))]
  (hΓ : ∀ z : Subgroup.center H, z.val ∈ Γ → ∀ y, R z.val y = y)
  (dg : Measure H) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (hsur : Function.Surjective p) [TotallyDisconnectedSpace (G i)]

include hp hn hc hω hΓ hsur in
/-- A nonzero trace of the tested product forces nonvanishing of the local
character. The product with the normalized level in its place need only
have a bounded realization. -/
theorem HasKPTraceValue.distribution_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (G i) V} (hρ : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (hsep : OccurrencesSeparate R (p.comp (RestrictedProduct.mulSingleMonoidHom K i)) ρ)
    (a : Corner μ J hJ) (hoff : ∀ k, k ≠ i → f' k = f k)
    (h0 : f i = kpFullLevel μ ν ω J hJ)
    (h1 : f' i = centerAverage ν ω (Character.cornerTestFunction μ J hJ a))
    (hb : HasKPBoundedProduct p t R dg f) {v : ℂ} (ht : HasKPTraceValue p t R dg f' v)
    (hv : v ≠ 0) : Character.distribution μ ρ hρ (Character.cornerTestFunction μ J hJ a) ≠ 0 := by
  obtain ⟨u,T,hu,hm,ht',hT⟩ := hb
  obtain ⟨s,S,hs,hm',hs',hS,htc,rfl⟩ := ht
  have : u.μ.IsHaarMeasure := hm ▸ (inferInstance : t.μ.IsHaarMeasure)
  have he : S = kpInsertedOperator hp i μ J hJ R hn hc a ∘L T := by
    ext y
    rw [hS, ContinuousLinearMap.comp_apply, hT]
    exact ht'.level_action hp i μ ν ω hω J hJ (Character.cornerTestFunction μ J hJ a)
      (Corner.rightInvariant μ J hJ a) hoff h0 h1 hsur hs' (hu.symm.trans hs) (hm.symm.trans hm') R hc hΓ dg y
  have hl := kpCornerOperator_level μ J hJ R (p.comp (RestrictedProduct.mulSingleMonoidHom K i)) hn
    (fun y => (hc y).comp (kpTestInsertion hp i).continuous) hρ.1 hsep
  have ha : cornerAction μ ρ hρ.1 J hJ a ≠ 0 := by
    intro hz
    apply hv
    rw [he,kpInsertedOperator,hl.ker a hz,ContinuousLinearMap.zero_comp,operatorTrace_zero]
  let := hρ.2 J
  have htc' := hl.recover (exists_cornerAction_eq μ hρ hi J hJ) T
    (ht'.level_unit hp i μ ν ω hω J hJ R hn hc hΓ dg T hT hsur h0)
    (ht'.level_commute hp i μ ν ω hω J hJ R hn hc hΓ dg T hT hsur h0) a ha (he ▸ htc)
  have hd := (ht'.level_trace hp i μ ν ω hω J hJ R hn hc hΓ dg T hT hsur h0 hρ hi hsep htc' a hoff
    h1 hs' (hu.symm.trans hs) (hm.symm.trans hm') S hS).2
  exact left_ne_zero_of_mul (hd ▸ hv)

end Langlands.KazhdanPatterson
