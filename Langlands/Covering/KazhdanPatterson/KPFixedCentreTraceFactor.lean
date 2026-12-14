import Langlands.Covering.KazhdanPatterson.KPFixedCentreFiniteTrace
import Langlands.Representation.Character.ProportionalSeparation

/-! # Factoring the trace with one scalar for all local levels -/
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

/-- Use the prescribed factors on `D` and the background family elsewhere. -/
def kpTestPatch (D : Finset ι) (f : ∀ i, G i → ℂ) (b : ∀ i : D, G i.val → ℂ) (k : ι) : G k → ℂ :=
  if h : k ∈ D then b ⟨k,h⟩ else f k

variable {D : Finset ι} {b b' : ∀ i : D, G i.val → ℂ}

omit [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [BorelSpace H] [∀ i, TopologicalSpace (G i)] in
theorem HasKPTraceValue.patch (h : HasKPTraceValue p t R dg (kpTestPatch D f b) v)
    (c : D → ℂ) (hon : ∀ i : D, IsKPTraceChange p t R dg i.val (b i) (b' i) (c i)) :
    HasKPTraceValue p t R dg (kpTestPatch D f b') ((∏ i : D, c i) * v) := by
  let C := fun k => if hk : k ∈ D then c ⟨k,hk⟩ else 0
  have he : (∏ i : D, c i) = ∏ k ∈ D, C k := by
    rw [← Finset.prod_attach D C]
    exact Finset.prod_congr rfl fun (i : D) _ => by simp only [C, dite_eq_left i.property]
  rw [he]
  apply h.finite D C
  · intro k hk
    simp only [kpTestPatch, dite_eq_right hk]
  · intro k hk
    simp only [kpTestPatch, C, dite_eq_left hk]
    exact hon ⟨k,hk⟩

variable [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center H))]
  [dg.IsHaarMeasure] [dg.IsMulRightInvariant]
  (hc : ∀ y, Continuous fun g => R g y)
  (hΓ : ∀ z : Subgroup.center H, z.val ∈ Γ → ∀ y, R z.val y = y)
  (hsur : Function.Surjective p)

include hc hΓ hsur in
omit [∀ i, TopologicalSpace (G i)] in
theorem HasKPTraceValue.unique {v' : ℂ} (h : HasKPTraceValue p t R dg f v)
    (h' : HasKPTraceValue p t R dg f v') : v = v' := by
  obtain ⟨s,S,hω,hm,hs,hS,_,he⟩ := h'
  exact (h.realized hc hΓ hsur hs hω hm S hS).2.symm.trans he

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
theorem exists_kpTraceFactor (W : ∀ i : D, OpenSubgroup (G i.val))
    (hbase : ∀ (J : ∀ i : D, OpenSubgroup (G i.val)) (hJ : ∀ i, IsCompact (J i : Set (G i.val))),
      (∀ i, J i ≤ W i) → ∃ v, HasKPTraceValue p t R dg
        (kpTestPatch D f (fun i => kpFullLevel (μ i) (ν i) (ω i) (J i) (hJ i))) v) :
    ∃ c : ℂ, ∀ a : ∀ i : D, SchwartzBruhat (G i.val), HasKPTraceValue p t R dg
      (kpTestPatch D f (fun i => centerAverage (ν i) (ω i) (a i)))
      ((∏ i : D, Character.distribution (μ i) (ρ i) (hρ i) (a i)) * c) := by
  let A := ∀ i : D, SchwartzBruhat (G i.val)
  let tr := fun (a : A) (i : D) => Character.distribution (μ i) (ρ i) (hρ i) (a i)
  let P := fun (a : A) (c : ℂ) => HasKPTraceValue p t R dg
    (kpTestPatch D f (fun i => centerAverage (ν i) (ω i) (a i))) ((∏ i, tr a i) * c)
  choose a₀ ha₀ using fun i => CharacterSeparation.exists_distribution_ne_zero (μ i) (hρ i) (hi i)
  have hne : (∏ i, tr a₀ i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => ha₀ i
  have pair (a : A) : ∃ c, P a₀ c ∧ P a c := by
    choose J hle hJ hb using fun i => TestFunction.commonCompactOpenBiInvariance (G i.val)
      {a₀ i, a i} (W i)
    obtain ⟨v,hv⟩ := hbase J hJ hle
    let d := fun i => (Module.finrank ℂ (fixedVectors (ρ i) (J i).toSubgroup) : ℂ)
    have hp' (u : A) (hu : ∀ i, u i ∈ ({a₀ i, a i} : Finset _)) : P u (v / ∏ i, d i) := by
      unfold P
      have he : (∏ i, tr u i) * (v / ∏ i, d i) = (∏ i, tr u i / d i) * v := by
        rw [Finset.prod_div_distrib, div_mul_eq_mul_div, mul_div_assoc]
      rw [he]
      apply hv.patch
      intro i
      let r : Corner (μ i) (J i) (hJ i) := ⟨u i, hb i _ (hu i)⟩
      exact isKPTraceChange_corner hc hΓ hsur hp hn i.val (μ i) (ν i) (ω i) (hω i)
        (J i) (hJ i) (hρ i) (hi i) (hsep i) r
    exact ⟨_, hp' a₀ (by simp), hp' a (by simp)⟩
  obtain ⟨c,hc₀,_⟩ := pair a₀
  refine ⟨c,fun a => ?_⟩
  obtain ⟨c',hc₀',ha⟩ := pair a
  have he : c = c' := mul_left_cancel₀ hne (HasKPTraceValue.unique hc hΓ hsur hc₀ hc₀')
  exact he.symm ▸ ha

end Langlands.KazhdanPatterson
