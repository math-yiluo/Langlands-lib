import Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorFactor

/-! # Local trace products indexed by an embedding of a finite type -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory HarmonicAnalysis Hecke Hecke.HeckeAlgebra
open Analysis.OperatorIdeals TraceFormula.RestrictedTensor
open scoped CompactlySupported RestrictedProduct Classical

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {H : Type*} [Group H] [TopologicalSpace H]
  {p : (Πʳ i, [G i, K i]) →* H} [IsTopologicalGroup H] [T2Space H]
  [LocallyCompactSpace H] [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  {Γ : Subgroup H} {t : KPTraceCentralTest Γ} {f : ∀ i, G i → ℂ}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
set_option Elab.async false
set_option maxHeartbeats 2000000
variable {ω : ∀ i, Subgroup.center (G i) →* ℂˣ}
  [∀ i, MeasurableSpace (G i)] [∀ i, BorelSpace (G i)]
  {I : Type} [Fintype I]

/-- The same scalar works for every trace value with the prescribed
complement and the indicated central averages on the selected coordinates. -/
def HasKPIndexedTraceFactor (p : (Πʳ i, [G i, K i]) →* H) (t : KPTraceCentralTest Γ)
    (R : H →* (E →L[ℂ] E)) (dg : Measure H) (f : ∀ i, G i → ℂ) (v : I ↪ ι)
    [∀ i, IsTopologicalGroup (G (v i))] [∀ i, T2Space (G (v i))]
    [∀ i, LocallyCompactSpace (G (v i))] [∀ i, TotallyDisconnectedSpace (G (v i))]
    (α : ∀ k, Measure (Subgroup.center (G k))) (ω : ∀ k, Subgroup.center (G k) →* ℂˣ)
    (μ : ∀ i, Measure (G (v i))) [∀ i, (μ i).IsHaarMeasure]
    {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (ρ : ∀ i, Representation ℂ (G (v i)) (U i)) (hρ : ∀ i, IsAdmissible (ρ i)) (c : ℂ) : Prop :=
  ∀ (a : ∀ i, SchwartzBruhat (G (v i))) (f' : ∀ k, G k → ℂ) (z : ℂ),
    (∀ i, f' (v i) = centerAverage (α (v i)) (ω (v i)) (a i)) →
    (∀ k ∉ Set.range v, f' k = f k) → HasKPTraceValue p t R dg f' z →
    z = (∏ i, Character.distribution (μ i) (ρ i) (hρ i) (a i)) * c

variable [t.μ.IsHaarMeasure] [DiscreteTopology (Γ.subgroupOf (Subgroup.center H))]

/-- Apply finite patch recovery along an arbitrary finite injection. Only
the groups in its image need to be totally disconnected. -/
theorem HasKPFullProducts.exists_indexed_factor (h : HasKPFullProducts p t ω) (hf : IsKPRestrictedTest K ω f)
    (R : H →* (E →L[ℂ] E)) (hn : ∀ g y, ‖R g y‖ = ‖y‖) (hc : ∀ y, Continuous fun g => R g y)
    (hΓ : ∀ z : Subgroup.center H, z.val ∈ Γ → ∀ y, R z.val y = y)
    (hp : Continuous p) (hsur : Function.Surjective p)
    (dg : Measure H) [dg.IsHaarMeasure] [dg.IsMulRightInvariant] (v : I ↪ ι)
    [∀ i, IsTopologicalGroup (G (v i))] [∀ i, T2Space (G (v i))]
    [∀ i, LocallyCompactSpace (G (v i))] [∀ i, SecondCountableTopology (G (v i))]
    [∀ i, TotallyDisconnectedSpace (G (v i))]
    (α : ∀ k, Measure (Subgroup.center (G k))) [∀ k, IsFiniteMeasureOnCompacts (α k)]
    [∀ k, (α k).IsMulRightInvariant] (hω : ∀ k, Continuous (ω k))
    (μ : ∀ i, Measure (G (v i))) [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant]
    {U : I → Type} [∀ i, AddCommGroup (U i)] [∀ i, Module ℂ (U i)]
    (ρ : ∀ i, Representation ℂ (G (v i)) (U i)) (hρ : ∀ i, IsAdmissible (ρ i))
    (hi : ∀ i, (ρ i).IsIrreducible)
    (hsep : ∀ i, OccurrencesSeparate R (p.comp (RestrictedProduct.mulSingleMonoidHom K (v i))) (ρ i)) :
    ∃ c, HasKPIndexedTraceFactor p t R dg f v α ω μ ρ hρ c := by
  let Y := Finset.univ.map v
  let g : I ≃ Y := Equiv.ofBijective (fun i => ⟨v i, Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩⟩)
    ⟨fun _ _ h => v.injective (congrArg Subtype.val h), by
      intro k
      obtain ⟨i,_,hi⟩ := Finset.mem_map.mp k.property
      exact ⟨i,Subtype.ext hi⟩⟩
  have : ∀ k : Y, IsTopologicalGroup (G k.val) := by
    intro k
    obtain ⟨i,rfl⟩ := g.surjective k
    exact inferInstanceAs (IsTopologicalGroup (G (v i)))
  have : ∀ k : Y, T2Space (G k.val) := by
    intro k
    obtain ⟨i,rfl⟩ := g.surjective k
    exact inferInstanceAs (T2Space (G (v i)))
  have : ∀ k : Y, LocallyCompactSpace (G k.val) := by
    intro k
    obtain ⟨i,rfl⟩ := g.surjective k
    exact inferInstanceAs (LocallyCompactSpace (G (v i)))
  have : ∀ k : Y, SecondCountableTopology (G k.val) := by
    intro k
    obtain ⟨i,rfl⟩ := g.surjective k
    exact inferInstanceAs (SecondCountableTopology (G (v i)))
  have : ∀ k : Y, TotallyDisconnectedSpace (G k.val) := by
    intro k
    obtain ⟨i,rfl⟩ := g.surjective k
    exact inferInstanceAs (TotallyDisconnectedSpace (G (v i)))
  have he : ∀ k : Y, ∃ (m : Measure (G k.val)) (_ : m.IsHaarMeasure) (_ : m.IsMulRightInvariant)
      (π : Representation ℂ (G k.val) (U (g.symm k))) (hπ : IsAdmissible π)
      (b : (∀ i, SchwartzBruhat (G (v i))) → SchwartzBruhat (G k.val)),
      π.IsIrreducible ∧ OccurrencesSeparate R (p.comp (RestrictedProduct.mulSingleMonoidHom K k.val)) π ∧
      ∀ (a : ∀ i, SchwartzBruhat (G (v i))) (f' : ∀ k, G k → ℂ),
        (∀ i, f' (v i) = centerAverage (α (v i)) (ω (v i)) (a i)) →
        f' k.val = centerAverage (α k.val) (ω k.val) (b a) ∧
        Character.distribution m π hπ (b a) =
          Character.distribution (μ (g.symm k)) (ρ (g.symm k)) (hρ (g.symm k)) (a (g.symm k)) := by
    intro k
    obtain ⟨i,rfl⟩ := g.surjective k
    rw [g.symm_apply_apply]
    exact ⟨μ i, inferInstanceAs (μ i).IsHaarMeasure, inferInstanceAs (μ i).IsMulRightInvariant,
      ρ i, hρ i, fun a => a i, hi i, hsep i, fun _ _ h => ⟨h i,rfl⟩⟩
  choose m hm hm' π hπ b hir hs ha using he
  have hb := h.boundedPatches hf R hn hc dg Y (fun k => α k.val)
  obtain ⟨c,hc'⟩ := hb.exists_scalar (G := G) (K := K) (p := p) (t := t) (dg := dg) (f := f)
    hc hΓ hsur m (fun k : Y => α k.val) (fun k => ω k.val) (fun k => hω k.val) hp hn π hπ hir hs
  refine ⟨c, ?_⟩
  intro a f' z hon hoff ht
  have hf' : kpTestPatch Y f (fun k => centerAverage (α k.val) (ω k.val) (b k a)) = f' := by
    funext k
    by_cases hk : k ∈ Y
    · rw [kpTestPatch, dite_eq_left hk]
      exact (ha ⟨k,hk⟩ a f' hon).1.symm
    rw [kpTestPatch, dite_eq_right hk]
    exact (hoff k (fun ⟨i,hi⟩ => hk (Finset.mem_map.mpr ⟨i,Finset.mem_univ i,hi⟩))).symm
  rw [hc' (fun k => b k a) z (hf'.symm ▸ ht)]
  congr 1
  exact Fintype.prod_equiv g.symm _ _ (fun k => (ha k a f' hon).2)

end Langlands.KazhdanPatterson
