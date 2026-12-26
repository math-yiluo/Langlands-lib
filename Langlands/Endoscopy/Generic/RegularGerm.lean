import Langlands.Endoscopy.Generic.GermOrbitsProof

/-! # From regular orbit representatives to a full invariant fiber -/

namespace Langlands.Endoscopy.Generic
open MulAction MeasureTheory HarmonicAnalysis Tempered
universe g i

theorem regularGerm (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {Y : Type} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y] [MulAction G Y]
    {O : Type} [Fintype O] (x : O → Y) (a₀ : O) (R₀ : Distribution Y)
    {b : ℕ} (χ : Y → Fin b → F) (N : Set Y) (P : Y → Prop) (d : ℕ) (dim : Y → ℕ)
    (hinv : ∀ (g : G) y, χ (g • y) = χ y) (he : χ ⁻¹' {χ 0} = N)
    (hf : (Set.range (fun y : N => orbit G y.val)).Finite)
    (hx : ∀ a, x a ∈ N ∧ P (x a))
    (hu : ∀ y, y ∈ N ∧ P y ↔ ∃! a, y ∈ orbit G (x a))
    (hc : ∀ y ∈ N, P y → IsClosed (N \ orbit G y))
    (hd : ∀ y ∈ N, P y → dim y = d) (hl : ∀ y ∈ N, ¬ P y → dim y < d)
    (hm : ∀ y ∈ N, OrbitModulus F G y (dim y))
    (hq : ∀ y ∈ N, ∃ R, QuotientOrbital μ y R) (h₀ : QuotientOrbital μ (x a₀) R₀)
    (I : Type i) :
    ∃ (D : CharacterGerm.{i,0,0,0} I Y O) (z : D.K → Y),
      D.dim = d ∧ D.regular a₀ = R₀ ∧
      χ ⁻¹' {χ 0} = (⋃ a, orbit G (x a)) ∪ ⋃ j, orbit G (z j) ∧
      (∀ a, IsClosed (χ ⁻¹' {χ 0} \ orbit G (x a))) ∧
      (∀ a b, x a ∈ orbit G (x b) → a = b) ∧ (∀ a j, x a ∉ orbit G (z j)) ∧
      (∀ j k, z j ∈ orbit G (z k) → j = k) ∧
      (∀ a, QuotientOrbital μ (x a) (D.regular a)) ∧
      (∀ j, QuotientOrbital μ (z j) (D.lower j)) ∧
      (∀ a, OrbitModulus F G (x a) D.dim) ∧ (∀ j, OrbitModulus F G (z j) (D.lowerDim j)) := by
  have hs : ∀ y ∈ N, orbit G y ⊆ N := by
    rw [← he]
    rintro y hy _ ⟨g,rfl⟩
    exact (hinv g y).trans (show χ y = χ 0 from hy)
  have hdrop : ∀ y ∈ N, (∀ a, y ∉ orbit G (x a)) → dim y < d := by
    intro y hy h
    apply hl y hy
    intro hp
    obtain ⟨a,ha,_⟩ := (hu y).mp ⟨hy,hp⟩
    exact h a ha
  obtain ⟨D,z,hdim,hr,_,hcover,hsep,hzz,hreg,hlo,hmr,hml⟩ :=
    germOrbits F μ x a₀ R₀ N d dim hf hs (fun a => (hx a).1)
      (fun a => hd _ (hx a).1 (hx a).2) hdrop hm hq h₀ I
  refine ⟨D,z,hdim,hr,he.trans hcover,?_,?_,hsep,hzz,hreg,hlo,hmr,hml⟩
  · rw [he]
    exact fun a => hc _ (hx a).1 (hx a).2
  · exact fun a b h => ((hu _).mp (hx a)).unique (mem_orbit_self _) h

end Langlands.Endoscopy.Generic
