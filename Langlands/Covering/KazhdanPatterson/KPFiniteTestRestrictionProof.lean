import Langlands.Covering.KazhdanPatterson.KPFiniteTestRestrictionStatement
import Langlands.Analysis.TraceClassIdealProof
import Langlands.Representation.Archimedean.HilbertIntertwinerEvaluation

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.HarmonicAnalysis Langlands.TraceFormula.RestrictedTensor
open Langlands.Archimedean Langlands.Analysis.OperatorIdeals Langlands.UnitaryOccurrence
open scoped _root_.InnerProductSpace

attribute [local irreducible] IsTraceClass leftModulus operatorTrace

/-- The projections onto fixed vectors intertwine even if the image of the
intertwiner is not the whole ambient space. -/
theorem kpFixedProjectionIntertwines {G E F : Type} [Group G]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (π : G →* (E →L[ℂ] E)) (R : G →* (F →L[ℂ] F))
    (hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (hr : ∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (K : Subgroup G) (j : E →L[ℂ] F) (hj : ∀ g x, j (π g x) = R g (j x)) :
    (fixedSpace R K).starProjection ∘L j = j ∘L (fixedSpace π K).starProjection := by
  have hm (x : E) (hx : x ∈ fixedSpace π K) : j x ∈ fixedSpace R K :=
    mem_fixedSpace.mpr fun g hg => by rw [← hj, mem_fixedSpace.mp hx g hg]
  have hd (x : F) (hx : x ∈ fixedSpace R K) : j.adjoint x ∈ fixedSpace π K := by
    refine mem_fixedSpace.mpr fun g hg => ?_
    have he : j.adjoint (R g x) = π g (j.adjoint x) :=
      adjoint_mem_boundedIntertwiners π R hu hr ⟨j, hj⟩ g x
    rw [← he, mem_fixedSpace.mp hx g hg]
  ext1 x
  simp only [ContinuousLinearMap.comp_apply]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hm _ ((fixedSpace π K).starProjection_apply_mem x)) (fun w hw => ?_)
  rw [← map_sub, ← ContinuousLinearMap.adjoint_inner_right]
  exact Submodule.starProjection_inner_eq_zero x _ (hd w hw)

set_option maxHeartbeats 1500000 in
/-- The level projection can also be applied on the left after compression.
Trace class of these projected compressions suffices. -/
theorem kpProjectedTestRestriction :
  ∀ (H G : Type) [Group H] [Group G]
    (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    (σ : H →* (E →L[ℂ] E)) (π : G →* (E →L[ℂ] E)) (R : G →* (F →L[ℂ] F)),
    (∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    (∀ g x y, ⟪R g x, R g y⟫_ℂ = ⟪x, y⟫_ℂ) →
    (∀ h g, Commute (σ h) (π g)) →
    ∀ j : E →L[ℂ] F, j.adjoint ∘L j = 1 → (∀ g x, j (π g x) = R g (j x)) →
    ∀ (S : Type) [Fintype S] [DecidableEq S] (D : S → Type) [∀ v, Group (D v)]
      [∀ v, TopologicalSpace (D v)] [∀ v, IsTopologicalGroup (D v)] [∀ v, T2Space (D v)]
      [∀ v, LocallyCompactSpace (D v)] [∀ v, TotallyDisconnectedSpace (D v)]
      [∀ v, SecondCountableTopology (D v)] [∀ v, MeasurableSpace (D v)] [∀ v, BorelSpace (D v)]
      (μ : ∀ v, Measure (D v)) [∀ v, (μ v).IsHaarMeasure] (ι : ∀ v, D v →* G)
      (V : S → Type) [∀ v, AddCommGroup (V v)] [∀ v, Module ℂ (V v)]
      (ρ : ∀ v, Representation ℂ (D v) (V v)) (ha : ∀ v, IsAdmissible (ρ v))
      (hn : ∀ g x, ‖π g x‖ = ‖x‖) (hc : ∀ v x, Continuous fun g => π (ι v g) x),
    (∀ v, (ρ v).IsIrreducible) → (∀ v, OccurrencesSeparate π (ι v) (ρ v)) →
    (∀ v w, v ≠ w → ∀ g h, Commute (π (ι v g)) (π (ι w h))) →
    ∀ (hn' : ∀ g x, ‖R g x‖ = ‖x‖) (hc' : ∀ v x, Continuous fun g => R (ι v g) x)
      (K : Subgroup G),
    let P := (fixedSpace π K).starProjection
    P ≠ 0 → (∀ v g, Commute P (π (ι v g))) →
    ∀ (L : E →L[ℂ] E) (L' : F →L[ℂ] F), (∀ g, Commute L (π g)) → L' ∘L j = j ∘L L →
    let l := (Finset.univ : Finset S).toList
    let T := fun (f : ∀ v, SchwartzBruhat (D v)) =>
      (l.map fun v => heckeOperator (μ v) R (ι v) hn' (hc' v) (f v)).prod ∘L L'
    (∀ f, j.adjoint ∘L T f ∘L j = localProd μ π ι hn hc (fun v => (ha v).1) l
      (fun v => Hecke.integratedAction (μ v) (ρ v) (ha v).1 (f v)) ∘L L) ∧
    (∀ f, P ∘L j.adjoint ∘L T f ∘L j = localProd μ π ι hn hc (fun v => (ha v).1) l
      (fun v => Hecke.integratedAction (μ v) (ρ v) (ha v).1 (f v)) ∘L (L ∘L P)) ∧
    ((∀ f, IsTraceClass (P ∘L j.adjoint ∘L T f ∘L j)) →
      ∃ Z : E →L[ℂ] E, Z ≠ 0 ∧ (∀ h, Commute Z (σ h)) ∧ IsTraceClass (Z ∘L L)) := by
  intro H G _ _ E F _ _ _ _ _ _ σ π R hu hr hcomm j hjj hj S _ _ D _ _ _ _ _ _ _ _ _ μ _ ι
    V _ _ ρ ha hn hc hirr hsep hdis hn' hc' K P hp hpv L L' hL hL' l T
  have hprod (f : ∀ v, SchwartzBruhat (D v)) :
      j.adjoint ∘L T f ∘L j = localProd μ π ι hn hc (fun v => (ha v).1) l
        (fun v => Hecke.integratedAction (μ v) (ρ v) (ha v).1 (f v)) ∘L L := by
    let a := fun v => heckeOperator (μ v) R (ι v) hn' (hc' v) (f v)
    let b := fun v => localOperator (μ v) π (ι v) hn (hc v) (ha v).1
      (Hecke.integratedAction (μ v) (ρ v) (ha v).1 (f v))
    have hi (v) (x : E) : a v (j x) = j (b v x) := by
      unfold a b
      rw [localOperator_integratedAction _ _ _ _ _ _ (hsep v), heckeOperator_apply,
        heckeOperator_apply]
      have hi : Integrable (fun y => f v y • π (ι v y) x) (μ v) :=
        Langlands.TraceFormula.IsotypicTrace.testFunction_orbit_integrable (π.comp (ι v))
          (μ v) (hc v) (f v) x
      rw [← j.integral_comp_comm hi]
      simp only [map_smul, hj]
    have hl (s : List S) (x : E) : (s.map a).prod (j x) = j ((s.map b).prod x) := by
      induction s with
      | nil => rfl
      | cons v u ih =>
        simp only [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih, hi]
    ext1 x
    change j.adjoint ((l.map a).prod (L' (j x))) = (l.map b).prod (L x)
    have he : L' (j x) = j (L x) := DFunLike.congr_fun hL' _
    rw [he, hl]
    exact DFunLike.congr_fun hjj _
  have hK (M : E →L[ℂ] E) (hm : ∀ g, Commute M (π g)) : Commute P M :=
    kpFixedProjectionIntertwines π π hu hu K M fun g x => DFunLike.congr_fun (hm g).eq x
  have hPL := hK L hL
  have hleft (f : ∀ v, SchwartzBruhat (D v)) :
      P ∘L j.adjoint ∘L T f ∘L j = localProd μ π ι hn hc (fun v => (ha v).1) l
        (fun v => Hecke.integratedAction (μ v) (ρ v) (ha v).1 (f v)) ∘L (L ∘L P) := by
    rw [hprod, ← ContinuousLinearMap.comp_assoc,
      localProd_commute_of_commute μ π ι hn hc (fun v => (ha v).1) hsep
        (fun v _ => ⟨f v, rfl⟩) P (fun v _ g => (hpv v g).eq),
      ContinuousLinearMap.comp_assoc, show P ∘L L = L ∘L P from hPL.eq]
  refine ⟨hprod, hleft, fun hT => ?_⟩
  have hps (h) := hK (σ h) (hcomm h)
  have hr (v : S) : ∃ (ψ : Module.Dual ℂ (V v)) (w : V v), ψ w = 1 ∧
      IsSmoothFiniteRank (ρ v) (ψ.smulRight w) := by
    obtain ⟨x, h⟩ := exists_ne_zero_of_isIrreducible (hirr v)
    obtain ⟨K, hK, ψ, w, hr, h1⟩ := exists_rankOne_of_ne_zero (ha v).1 h
    exact ⟨ψ, w, h1, hr.isSmoothFiniteRank hK⟩
  choose ψ w h1 he using hr
  let e := fun v => (ψ v).smulRight (w v)
  let hs := fun v => (ha v).1
  let M := localProd μ π ι hn hc hs l
  let J := M e
  let Q := J ∘L P
  have hl : l.Nodup := Finset.nodup_toList _
  have hC : ∀ p q, p ≠ q → ∀ g h, π (ι p g) ∘L π (ι q h) = π (ι q h) ∘L π (ι p g) :=
    fun p q h g k => (hdis p q h g k).eq
  have hH (p) {z : Module.End ℂ (V p)} (hz : IsSmoothFiniteRank (ρ p) z) :
      IsHeckeOperator (μ p) (ρ p) (hs p) z :=
    isHeckeOperator_of_isSmoothFiniteRank (μ p) (ha p) (hirr p) hz
  have hcommM (z : ∀ v, Module.End ℂ (V v)) (hz : ∀ v ∈ l, IsSmoothFiniteRank (ρ v) (z v))
      (B : E →L[ℂ] E) (hB : ∀ v g, Commute B (π (ι v g))) : Commute B (M z) :=
    localProd_commute_of_commute μ π ι hn hc hs hsep (fun v hv => hH v (hz v hv)) B
      (fun v _ g => (hB v g).eq)
  have hQ : Q ≠ 0 := localProd_comp_ne_zero μ π ι hn hc ha hirr hsep hC hl h1 he P
    (fun p _ g => (hpv p g).eq) hp
  have hQσ (h) : Commute Q (σ h) :=
    ((hcommM e (fun v _ => he v) _ (fun v g => hcomm h (ι v g))).mul_right (hps h).symm).symm
  refine ⟨Q, hQ, hQσ, ?_⟩
  have ht (v) : ∃ f : SchwartzBruhat (D v), Hecke.integratedAction (μ v) (ρ v) (hs v) f = e v :=
    hH v (he v)
  choose f hf using ht
  have htc := hT f
  rw [hleft, show (fun v =>
    Hecke.integratedAction (μ v) (ρ v) (ha v).1 (f v)) = e from funext hf] at htc
  change IsTraceClass ((M e ∘L P) ∘L L)
  rw [ContinuousLinearMap.comp_assoc, show P ∘L L = L ∘L P from hPL.eq]
  exact htc

set_option maxHeartbeats 1500000 in
/-- Compress a finite product of actual tests and produce a nonzero operator
for the trace-class criterion on the commuting factor. -/
theorem kpFiniteTestRestriction : KPFiniteTestRestrictionStatement := by
  intro H G _ _ E F _ _ _ _ _ _ σ π R hu hr hcomm j hjj hj S _ _ D _ _ _ _ _ _ _ _ _ μ _ ι
    V _ _ ρ ha hn hc hirr hsep hdis hn' hc' K P P' hp hpv L L' hL hL' l T
  have hP : P' ∘L j = j ∘L P := kpFixedProjectionIntertwines π R hu hr K j hj
  let T₀ := fun (f : ∀ v, SchwartzBruhat (D v)) =>
    (l.map fun v => heckeOperator (μ v) R (ι v) hn' (hc' v) (f v)).prod ∘L L'
  obtain ⟨hprod, hleft, htrace⟩ := kpProjectedTestRestriction H G E F σ π R hu hr hcomm j hjj hj
    S D μ ι V ρ ha hn hc hirr hsep hdis hn' hc' K hp hpv L L' hL hL'
  have he (f) : j.adjoint ∘L T f ∘L j = (j.adjoint ∘L T₀ f ∘L j) ∘L P := by
    ext1 x
    change j.adjoint (T₀ f (P' (j x))) = j.adjoint (T₀ f (j (P x)))
    rw [show P' (j x) = j (P x) from DFunLike.congr_fun hP x]
  have hr' (f) := (he f).trans (congrArg (fun B => B ∘L P) (hprod f))
  refine ⟨fun f => (hr' f).trans (ContinuousLinearMap.comp_assoc _ _ _), fun hT => htrace ?_⟩
  intro f
  have ht := isTraceClass_sandwich (T f) j.adjoint j (hT f)
  rw [ContinuousLinearMap.comp_assoc, hr' f, ContinuousLinearMap.comp_assoc] at ht
  rw [hleft]
  exact ht

end Langlands.KazhdanPatterson
