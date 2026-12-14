import Langlands.Covering.KazhdanPatterson.KPFixedCentreCornerTrace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRightInsertion

/-! # Extracting a local character from a full product -/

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
  (hp : Continuous p) (i : ι) [IsTopologicalGroup (G i)] [T2Space (G i)]
  [LocallyCompactSpace (G i)] [SecondCountableTopology (G i)]
  [MeasurableSpace (G i)] [BorelSpace (G i)]
  (μ : Measure (G i)) [μ.IsHaarMeasure] (ν : Measure (Subgroup.center (G i)))
  [IsFiniteMeasureOnCompacts ν] (ω : Subgroup.center (G i) →* ℂˣ) (hω : Continuous ω)

variable [μ.IsMulRightInvariant]
  (J : OpenSubgroup (G i)) (hJ : IsCompact (J : Set (G i)))
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  (R : H →* (E →L[ℂ] E)) (hn : ∀ g y, ‖R g y‖ = ‖y‖) (hc : ∀ y, Continuous fun g => R g y)

/-- The operator of the local corner acting by single-place insertion. -/
def kpInsertedOperator (a : Corner μ J hJ) : E →L[ℂ] E :=
  kpCornerOperator μ J hJ R (p.comp (RestrictedProduct.mulSingleMonoidHom K i)) hn
    (fun y => (hc y).comp (kpTestInsertion hp i).continuous) a

variable [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center H))]
  (hΓ : ∀ z : Subgroup.center H, z.val ∈ Γ → ∀ y, R z.val y = y)
  (dg : Measure H) [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (T : E →L[ℂ] E) (hT : ∀ y, T y = ∫ g, t.cut g • R g y ∂dg)
  (hsur : Function.Surjective p) (ht : HasKPTestProduct p t.full f)
  (h0 : f i = kpFullLevel μ ν ω J hJ)

include hω hΓ hT hsur ht h0 in
omit [μ.IsMulRightInvariant] in
theorem HasKPTestProduct.level_unit : kpInsertedOperator hp i μ J hJ R hn hc 1 ∘L T = T := by
  ext y
  have he := ht.level_action hp i μ ν ω hω J hJ (normalizedIndicator μ J hJ)
    (normalizedIndicator_mem_biInvariant μ J hJ).2 (f' := f) (fun _ _ => rfl) h0 h0
    hsur ht rfl rfl R hc hΓ dg y
  rw [ContinuousLinearMap.comp_apply, hT]
  exact he.symm

include hω hΓ hT hsur ht h0 in
theorem HasKPTestProduct.level_commute (a : Corner μ J hJ) :
    T ∘L kpInsertedOperator hp i μ J hJ R hn hc a =
      kpInsertedOperator hp i μ J hJ R hn hc a ∘L T := by
  let u := Character.cornerTestFunction μ J hJ a
  let b : C_c(G i, ℂ) := ⟨⟨u, u.continuous⟩, u.hasCompactSupport⟩
  let F := Function.update f i (centerAverage ν ω u)
  have hoff (k : ι) (hk : k ≠ i) : F k = f k := Function.update_of_ne hk _ _
  have hon : F i = centerAverage ν ω u := Function.update_self _ _ _
  have hs : HasKPTestProduct p (t.translate μ (kpTestInsertion hp i) b).full F := by
    refine ht.translate hp i μ b hoff (fun g => ?_)
    rw [hon, h0]
    exact kpFullLevel_replace μ ν ω hω J hJ u (Corner.rightInvariant μ J hJ a) g
  ext y
  have he := ht.level_right_action hp i μ ν ω hω J hJ u (Corner.leftInvariant μ J hJ a)
    hoff h0 hon hsur hs rfl rfl R hc hΓ dg y
  rw [KPTraceCentralTest.translate_action _ _ _ _ dg R hc] at he
  have hi : Integrable (fun x => u x • R (kpTestInsertion hp i x) y) μ :=
    (u.continuous.smul ((hc y).comp (kpTestInsertion hp i).continuous)).integrable_of_hasCompactSupport
      u.hasCompactSupport.smul_right
  change T (∫ x, u x • R (kpTestInsertion hp i x) y ∂μ) =
    ∫ x, u x • R (kpTestInsertion hp i x) (T y) ∂μ
  rw [← T.integral_comp_comm hi, hT y]
  refine Eq.trans ?_ he.symm
  apply integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  rw [map_smul, hT]

variable [TotallyDisconnectedSpace (G i)]

include hp hn hc hω hΓ hT hsur ht h0 in
theorem HasKPTestProduct.level_trace {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (G i) V} (hρ : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (hsep : OccurrencesSeparate R (p.comp (RestrictedProduct.mulSingleMonoidHom K i)) ρ)
    (htc : IsTraceClass T) (a : Corner μ J hJ)
    (hoff : ∀ k, k ≠ i → f' k = f k)
    (h1 : f' i = centerAverage ν ω (Character.cornerTestFunction μ J hJ a))
    (hs : HasKPTestProduct p s.full f') (hΩ : t.ω = s.ω) (hm : t.μ = s.μ)
    (S : E →L[ℂ] E) (hS : ∀ y, S y = ∫ g, s.cut g • R g y ∂dg) :
    IsTraceClass S ∧ operatorTrace S =
      Character.distribution μ ρ hρ (Character.cornerTestFunction μ J hJ a) *
        kpLevelWeight (fixedVectors ρ J.toSubgroup) T := by
  have he : S = kpInsertedOperator hp i μ J hJ R hn hc a ∘L T := by
    ext y
    rw [hS, ContinuousLinearMap.comp_apply, hT]
    exact ht.level_action hp i μ ν ω hω J hJ (Character.cornerTestFunction μ J hJ a)
      (Corner.rightInvariant μ J hJ a) hoff h0 h1 hsur hs hΩ hm R hc hΓ dg y
  rw [he]
  refine ⟨(operatorTrace_comp_comm _ _ htc).1, ?_⟩
  exact kpCornerOperator_trace μ J hJ R (p.comp (RestrictedProduct.mulSingleMonoidHom K i)) hn
    (fun y => (hc y).comp (kpTestInsertion hp i).continuous) hρ hi hsep T htc
    (ht.level_unit hp i μ ν ω hω J hJ R hn hc hΓ dg T hT hsur h0)
    (ht.level_commute hp i μ ν ω hω J hJ R hn hc hΓ dg T hT hsur h0) a

end Langlands.KazhdanPatterson
