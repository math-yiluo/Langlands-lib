import Langlands.Endoscopy.Archimedean.CompactTransfer

/-! # Compact type bounds from the spectral transfer formula -/

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

theorem compactTransferReduction : CompactTransferReductionStatement := by
  classical
  intro I D _ _ A B T S R cuts hS hinj hR rows
  have vanishes (d : D) (s : Finset S.Label) (f : Source A) (hf : S.Supported s f)
      (y : (R d).Point) (hy : (rows d).orbit ((R d).label y) ∉ s) :
      (R d).transform (T d f) y = 0 := by
    rw [(rows d).evaluate]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [hf x (by rwa [(rows d).compatible y x hx]), mul_zero]
  have forward : ∀ Ω, ∃ Ω' : ∀ d, Finset (B d).Types, ∀ f, HasTypes A Ω f →
      ∀ d, (B d).Image (Ω' d) (T d f) := by
    intro Ω
    obtain ⟨s, hs⟩ := hS.1 Ω
    have finite (d : D) : ((rows d).orbit ⁻¹' (s : Set S.Label)).Finite :=
      s.finite_toSet.preimage' fun l _ => (rows d).finite l
    choose Ω' hΩ' using fun d => (hR d).2 (finite d).toFinset
    refine ⟨Ω', fun f hf d => ?_⟩
    have supp : (R d).Supported (finite d).toFinset (T d f) := by
      intro y hy
      apply vanishes d s f (hs f hf) y
      exact fun h => hy ((finite d).mem_toFinset.mpr h)
    obtain ⟨g, hg, eq⟩ := hΩ' d (T d f) supp
    exact (hinj d eq) ▸ hg
  refine ⟨?_, forward, ?_⟩
  · rintro f ⟨Ω, hf⟩ d
    obtain ⟨Ω', hΩ'⟩ := forward Ω
    exact ⟨Ω' d, hΩ' f hf d⟩
  intro Ω'
  choose s' hs' using fun d => (hR d).1 (Ω' d)
  have finite : (⋃ d, (rows d).orbit '' (s' d : Set (R d).Label)).Finite :=
    Set.finite_iUnion fun d => (s' d).finite_toSet.image (rows d).orbit
  let s := finite.toFinset
  obtain ⟨Ω, hΩ⟩ := hS.2 s
  refine ⟨Ω, fun f₀ hf₀ => ?_⟩
  obtain ⟨g, hkeep, hcut⟩ := cuts s f₀
  obtain ⟨f, hf, heq⟩ := hΩ g hcut
  refine ⟨f, hf, fun d => hinj d ?_⟩
  funext y
  by_cases hy : (rows d).orbit ((R d).label y) ∈ s
  · rw [(rows d).evaluate, (rows d).evaluate, heq]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [hkeep x (by rwa [(rows d).compatible y x hx])]
  · have hys : (R d).label y ∉ s' d := by
      intro h
      exact hy (finite.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨d, _, h, rfl⟩))
    have supp : S.Supported s f := fun x hx => by rw [heq, hcut x hx]
    exact (vanishes d s f supp y hy).trans (hs' d _ (hf₀ d) y hys).symm

end Langlands.Endoscopy.Archimedean.CompactTransfer
