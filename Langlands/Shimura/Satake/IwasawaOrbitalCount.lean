import Langlands.HarmonicAnalysis.CompactOpenQuotientCount
import Langlands.Shimura.Satake.IwasawaOrbitalConjugacy
import Langlands.Shimura.Satake.IwasawaOrbitalCountStatement

/-!
# Counting Satake and orbital supports
-/

open MeasureTheory
open scoped ENNReal

namespace Langlands.Shimura.SatakeAlgebra

open Langlands.Shimura.LevelHecke

variable {G : Type*} [Group G] {K B : Subgroup G}
  {Λ : Type*} [AddCommGroup Λ] {Ω : Type*} [CommRing Ω]
  (ν : IwasawaValuation K B Λ)

private def levelCosetInclusion (U K : Subgroup G) : U ⧸ K.subgroupOf U ↪ G ⧸ K where
  toFun := Quotient.map' (fun u : U => (u : G)) fun a b h => by
    simpa only [QuotientGroup.leftRel_apply, Subgroup.mem_subgroupOf,
      Subgroup.coe_mul, Subgroup.coe_inv] using h
  inj' := Quotient.ind₂' fun a b h => by
    simpa only [Quotient.map'_mk'', QuotientGroup.eq, Subgroup.mem_subgroupOf,
      Subgroup.coe_mul, Subgroup.coe_inv] using h

theorem IwasawaValuation.satakeSupport_finite (a : LevelHeckeAlgebra Ω K) (l : Λ) :
    (ν.satakeSupport a l).Finite :=
  (heckeFun a).support.finite_toSet.subset fun _ h => Finsupp.mem_support_iff.mpr h.2

/-- For a double coset test, its Satake coefficient is the count of its support slice. -/
theorem IwasawaValuation.satakeSupport_doubleCosetElement_ncard [Nontrivial Ω]
    (g : G) (hfin : (doubleCosets K g).Finite) (l : Λ) :
    ((ν.satakeSupport (doubleCosetElement Ω K g hfin) l).ncard : Ω) =
      (ν.satake Ω (doubleCosetElement Ω K g hfin)).coeff l := by
  classical
  rw [ν.satake_doubleCosetElement_coeff Ω g hfin l]
  congr 1
  have hSet : ν.satakeSupport (doubleCosetElement Ω K g hfin) l =
      ↑(hfin.toFinset.filter fun q => ν.coset q = l) := by
    ext q
    simp [IwasawaValuation.satakeSupport, heckeFun_doubleCosetElement, and_comm]
  rw [hSet, Set.ncard_coe_finset]

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Compare the two support counts by applying Haar scaling on the unipotent quotient. -/
theorem iwasawaOrbitalCount (ν : IwasawaValuation K B Λ) (Ω : Type*) [CommRing Ω]
    (U : Subgroup G) [MeasurableSpace U] [BorelSpace U] (μ : Measure U) :
    IwasawaOrbitalCountStatement ν Ω U μ := by
  intro hZero hOpen hCompact hHaar t ht e hLang c hMap a
  let includeCoset := levelCosetInclusion U K
  let translateCoset := fun q => t • includeCoset q
  let S := ν.satakeSupport a (ν t)
  let O := ν.orbitalSupport a t
  let S' := translateCoset ⁻¹' S
  let O' := includeCoset ⁻¹' O
  have hInjective : Function.Injective translateCoset :=
    (MulAction.injective t).comp includeCoset.injective
  have hRange {q : G ⧸ K} (hq : ν.coset q = 0) : q ∈ Set.range includeCoset := by
    obtain ⟨u, rfl⟩ := (hZero q).mp hq
    exact ⟨QuotientGroup.mk u, rfl⟩
  have hORange : O ⊆ Set.range includeCoset := fun _ h => hRange h.1
  have hSRange : S ⊆ Set.range translateCoset := by
    intro q hq
    have hVal := ν.coset_smul t ht (t⁻¹ • q)
    rw [smul_inv_smul] at hVal
    have hqVal : ν.coset q = ν t := hq.1
    have hqZero : ν.coset (t⁻¹ • q) = 0 := by
      simpa [hqVal] using hVal.symm
    obtain ⟨q', hq'⟩ := hRange hqZero
    exact ⟨q', by simp [translateCoset, hq']⟩
  have hSFinite : S'.Finite := (ν.satakeSupport_finite a (ν t)).preimage hInjective.injOn
  have hPreimage : e ⁻¹' (QuotientGroup.mk ⁻¹' S') = QuotientGroup.mk ⁻¹' O' := by
    ext u
    change (ν ((t * (e u : G)) : G) = ν t ∧
      heckeFun a (QuotientGroup.mk (t * (e u : G))) ≠ 0) ↔
        ν (u : G) = 0 ∧ orbitalValue a t (QuotientGroup.mk (u : G)) ≠ 0
    have hu (v : U) : ν (v : G) = 0 := (hZero _).mpr ⟨v, rfl⟩
    rw [ν.map_mem_mul _ _ ht, orbitalValue_mk, ← hLang u, hu u, hu (e u), add_zero]
    simp
  obtain ⟨hOFinite, hCount⟩ :=
    Langlands.HarmonicAnalysis.compactOpenQuotientCount (K.subgroupOf U) μ
      hOpen hCompact hHaar e c hMap S' O' hSFinite hPreimage
  have hOImage : includeCoset '' O' = O := Set.image_preimage_eq_iff.mpr hORange
  change O.Finite ∧ (O.ncard : ℝ≥0∞) = c * (S.ncard : ℝ≥0∞)
  refine ⟨hOImage ▸ hOFinite.image includeCoset, ?_⟩
  rw [show O'.ncard = O.ncard from
      Set.ncard_preimage_of_injective_subset_range includeCoset.injective hORange,
    show S'.ncard = S.ncard from
      Set.ncard_preimage_of_injective_subset_range hInjective hSRange] at hCount
  exact hCount

end Langlands.Shimura.SatakeAlgebra
