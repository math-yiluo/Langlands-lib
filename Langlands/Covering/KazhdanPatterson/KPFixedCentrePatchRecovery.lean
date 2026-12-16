import Langlands.Covering.KazhdanPatterson.KPFixedCentreLevelRecovery
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTraceFactor

/-! # Factoring summand traces from bounded local replacements -/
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

section Single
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
/-- Replace a single corner factor of a nonzero trace by its level unit.
The level operator is automatically trace class and has nonzero trace. -/
theorem HasKPTraceValue.recover_level {V : Type*} [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ (G i) V} (hρ : IsAdmissible ρ) (hi : ρ.IsIrreducible)
    (hsep : OccurrencesSeparate R (p.comp (RestrictedProduct.mulSingleMonoidHom K i)) ρ)
    (a : Corner μ J hJ) (hoff : ∀ k, k ≠ i → f' k = f k)
    (h0 : f i = kpFullLevel μ ν ω J hJ)
    (h1 : f' i = centerAverage ν ω (Character.cornerTestFunction μ J hJ a))
    (hb : HasKPBoundedProduct p t R dg f) {v : ℂ} (ht : HasKPTraceValue p t R dg f' v)
    (hv : v ≠ 0) : ∃ w : ℂ, w ≠ 0 ∧ HasKPTraceValue p t R dg f w := by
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
  refine ⟨operatorTrace T, ?_, u, T, hu, hm, ht', hT, htc', rfl⟩
  intro hz
  exact hv (by rw [hd, kpLevelWeight, hz, zero_div, mul_zero])

end Single

variable {D : Finset ι} {R : H →* (E →L[ℂ] E)} {dg : Measure H}

/-- All finite modifications on `D` by centrally averaged local tests
admit bounded realizations with the same central character and measure. -/
def HasKPBoundedPatches (p : (Πʳ i, [G i, K i]) →* H) (t : KPTraceCentralTest Γ)
    (R : H →* (E →L[ℂ] E)) (dg : Measure H) (f : ∀ i, G i → ℂ) (D : Finset ι)
    [∀ i : D, MeasurableSpace (G i.val)]
    (ν : ∀ i : D, Measure (Subgroup.center (G i.val)))
    (ω : ∀ i : D, Subgroup.center (G i.val) →* ℂˣ) : Prop :=
  ∀ a : ∀ i : D, SchwartzBruhat (G i.val), HasKPBoundedProduct p t R dg
    (kpTestPatch D f (fun i => centerAverage (ν i) (ω i) (a i)))

variable [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center H))]
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (hc : ∀ y, Continuous fun g => R g y)
  (hΓ : ∀ z : Subgroup.center H, z.val ∈ Γ → ∀ y, R z.val y = y)
  (hsur : Function.Surjective p)

variable [∀ i : D, IsTopologicalGroup (G i.val)] [∀ i : D, T2Space (G i.val)]
  [∀ i : D, LocallyCompactSpace (G i.val)] [∀ i : D, SecondCountableTopology (G i.val)]
  [∀ i : D, MeasurableSpace (G i.val)] [∀ i : D, BorelSpace (G i.val)]
  [∀ i : D, TotallyDisconnectedSpace (G i.val)]
  (μ : ∀ i : D, Measure (G i.val)) [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant]
  (ν : ∀ i : D, Measure (Subgroup.center (G i.val))) [∀ i, IsFiniteMeasureOnCompacts (ν i)]
  (ω : ∀ i : D, Subgroup.center (G i.val) →* ℂˣ) (hω : ∀ i, Continuous (ω i))
  (hp : Continuous p) (hn : ∀ g y, ‖R g y‖ = ‖y‖)
  {V : D → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (ρ : ∀ i : D, Representation ℂ (G i.val) (V i)) (hρ : ∀ i, IsAdmissible (ρ i))
  (hi : ∀ i, (ρ i).IsIrreducible)
  (hsep : ∀ i : D, OccurrencesSeparate R (p.comp (RestrictedProduct.mulSingleMonoidHom K i.val)) (ρ i))

include hc hΓ hsur hω hp hn hi hsep in
/-- A single nonzero trace is enough for trace factorization on a summand.
Recover all sufficiently small level operators one coordinate at a time. -/
theorem HasKPBoundedPatches.traceFactor (h : HasKPBoundedPatches p t R dg f D ν ω)
    (a : ∀ i : D, SchwartzBruhat (G i.val)) {v : ℂ}
    (ht : HasKPTraceValue p t R dg (kpTestPatch D f (fun i => centerAverage (ν i) (ω i) (a i))) v)
    (hv : v ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ ∀ b : ∀ i : D, SchwartzBruhat (G i.val), HasKPTraceValue p t R dg
      (kpTestPatch D f (fun i => centerAverage (ν i) (ω i) (b i)))
      ((∏ i : D, Character.distribution (μ i) (ρ i) (hρ i) (b i)) * c) := by
  choose W _ _ hw using fun i : D => TestFunction.commonCompactOpenBiInvariance
    (G i.val) {a i} ⊤
  let patch (b : ∀ i : D, SchwartzBruhat (G i.val)) :=
    kpTestPatch D f (fun i => centerAverage (ν i) (ω i) (b i))
  have hbase (J : ∀ i : D, OpenSubgroup (G i.val)) (hJ : ∀ i, IsCompact (J i : Set (G i.val)))
      (hle : ∀ i, J i ≤ W i) : ∃ z, HasKPTraceValue p t R dg
        (kpTestPatch D f (fun i => kpFullLevel (μ i) (ν i) (ω i) (J i) (hJ i))) z := by
    let u (i : D) := Character.cornerTestFunction (μ i) (J i) (hJ i) 1
    let b (s : Finset D) (i : D) := if i ∈ s then u i else a i
    have step (s : Finset D) : ∃ z, z ≠ 0 ∧ HasKPTraceValue p t R dg (patch (b s)) z := by
      induction s using Finset.induction_on with
      | empty => exact ⟨v, hv, by simpa only [b, Finset.notMem_empty, ↓reduceIte] using ht⟩
      | @insert i s hsi ih =>
        obtain ⟨z, hz, hz'⟩ := ih
        have hj : (J i).toSubgroup ≤ (W i).toSubgroup := hle i
        let x : Corner (μ i) (J i) (hJ i) :=
          ⟨a i, TestFunction.biInvariant_antitone hj hj (hw i _ (Finset.mem_singleton_self _))⟩
        refine HasKPTraceValue.recover_level hp i.val (μ i) (ν i) (ω i) (hω i) (J i) (hJ i) R hn hc
          hΓ dg hsur (hρ i) (hi i) (hsep i) x ?_ ?_ ?_ (h (b (insert i s))) hz' hz
        · intro k hk
          by_cases hm : k ∈ D
          · have hne : (⟨k,hm⟩ : D) ≠ i := fun he => hk (congrArg Subtype.val he)
            simp only [patch, kpTestPatch, dite_eq_left hm, b, Finset.mem_insert, hne, false_or]
          · simp only [patch, kpTestPatch, dite_eq_right hm]
        · simp only [patch, kpTestPatch, dite_eq_left i.property, b, Finset.mem_insert_self, ↓reduceIte]
          rfl
        · simp only [patch, kpTestPatch, dite_eq_left i.property, b, ite_eq_right hsi]
          rfl
    obtain ⟨z, _, hz⟩ := step Finset.univ
    refine ⟨z, ?_⟩
    have he : b Finset.univ = u := funext fun i => ite_eq_left (Finset.mem_univ i)
    rw [he] at hz
    exact hz
  obtain ⟨c, hval⟩ := exists_kpTraceFactor hc hΓ hsur μ ν ω hω hp hn ρ hρ hi hsep W hbase
  refine ⟨c, ?_, hval⟩
  exact right_ne_zero_of_mul ((ht.unique hc hΓ hsur (hval a)) ▸ hv)

include hc hΓ hsur hω hp hn hi hsep in
/-- The same scalar works for every trace that exists, even if none of the
bounded realizations has a nonzero trace. -/
theorem HasKPBoundedPatches.exists_scalar (h : HasKPBoundedPatches p t R dg f D ν ω) :
    ∃ c : ℂ, ∀ (a : ∀ i : D, SchwartzBruhat (G i.val)) (v : ℂ),
      HasKPTraceValue p t R dg (kpTestPatch D f (fun i => centerAverage (ν i) (ω i) (a i))) v →
      v = (∏ i : D, Character.distribution (μ i) (ρ i) (hρ i) (a i)) * c := by
  by_cases he : ∃ (a : ∀ i : D, SchwartzBruhat (G i.val)) (v : ℂ),
      HasKPTraceValue p t R dg (kpTestPatch D f (fun i => centerAverage (ν i) (ω i) (a i))) v ∧ v ≠ 0
  · obtain ⟨a, v, ht, hv⟩ := he
    obtain ⟨c, _, hval⟩ := h.traceFactor hc hΓ hsur μ ν ω hω hp hn ρ hρ hi hsep a ht hv
    exact ⟨c, fun b _ hb => hb.unique hc hΓ hsur (hval b)⟩
  · refine ⟨0, fun a v ht => ?_⟩
    rw [mul_zero]
    exact not_not.mp fun hv => he ⟨a, v, ht, hv⟩

end Langlands.KazhdanPatterson
