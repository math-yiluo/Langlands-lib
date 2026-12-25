import Langlands.Endoscopy.Archimedean.FiniteTypeTransfer
import Langlands.Endoscopy.Archimedean.CompactTransferProof
import Langlands.Endoscopy.Archimedean.WeylTruncationProof
import Langlands.Endoscopy.Archimedean.SpectralRowsProof
import Langlands.Endoscopy.Archimedean.CompactInterpolationProof

/-! # Simultaneous projection on all components and compact transfer -/

namespace Langlands.Endoscopy.Archimedean.CompactTransfer

open PW.Levi PW.Levi.Characters
open scoped Classical

namespace TraceModel

variable {A : Tests} {X : Type*} (M : TraceModel A X)

theorem preserves (σ : M.W) : PreservesTypes (data M.C) (types M.C) (M.action σ) := by
  intro y
  exact (mem_eigenSpan_iff M.C LinearMap.id _ _).mp (M.transport σ y)

theorem allows : M.coords.AllowsCuts :=
  (PW.weylTruncation _ _ M.action M.preserves).2.2.2 M.Φ M.image

theorem comparison : M.coords.TypeComparison A.bounded :=
  M.link.comparison M.interpolate.comparison

theorem realize (s : Finset X) (f : A.test) : ∃ g, M.Φ g = M.cut ↑s f := by
  obtain ⟨g, keep, drop⟩ := M.allows s f
  refine ⟨g, values_injective (data M.C) ?_⟩
  funext y
  by_cases hy : label (data M.C) (types M.C) y ∈ s
  · exact (keep y hy).trans (values_project_mem _ _ _ _ hy).symm
  · exact (drop y hy).trans (values_project_notMem _ _ _ _ hy).symm

end TraceModel

namespace StableModel

variable {B : Target} {H V : Type*} [Group H] [MulAction H V] (N : StableModel B H V)

theorem comparison : (auxiliary N.ν N.Ψ).TypeComparison B.Image := by
  apply compactInterpolation.2 B N.ordinary.coords _ id _ N.projection
    N.ordinary.allows N.ordinary.comparison
  intro x
  exact Set.finite_singleton x

end StableModel

section Components

variable {I X : Type*} {A : I → Tests} (M : ∀ k, TraceModel (A k) X)

theorem combined_allows : (combinedSpectrum M).AllowsCuts := by
  intro s f
  choose g keep drop using fun k => (M k).allows s (f k)
  refine ⟨g, ?_, ?_⟩
  · rintro ⟨⟨k, a⟩, y⟩ hy
    exact keep k ⟨a, y⟩ hy
  · rintro ⟨⟨k, a⟩, y⟩ hy
    exact drop k ⟨a, y⟩ hy

theorem combined_comparison [Finite I] :
    (combinedSpectrum M).TypeComparison (HasTypes A) := by
  constructor
  · intro Ω
    have finite (k : I) : {τ : (A k).Types | Sigma.mk k τ ∈ Ω}.Finite :=
      Ω.finite_toSet.preimage sigma_mk_injective.injOn
    choose s hs using fun k => (M k).comparison.1 (finite k).toFinset
    change I → Finset X at s
    have fin : (⋃ k, (s k : Set X)).Finite := Set.finite_iUnion fun k => (s k).finite_toSet
    refine ⟨fin.toFinset, ?_⟩
    rintro f hf ⟨⟨k, a⟩, y⟩ hy
    have hk : (A k).bounded (finite k).toFinset (f k) := by
      unfold Tests.bounded
      rw [Set.Finite.coe_toFinset]
      exact hf k
    exact hs k _ hk ⟨a, y⟩ fun h =>
      hy (fin.mem_toFinset.mpr (Set.mem_iUnion.mpr ⟨k, h⟩))
  · intro s
    choose Ω hΩ using fun k => (M k).comparison.2 s
    have fin : (⋃ k, Sigma.mk k '' (Ω k : Set (A k).Types) : Set (Types A)).Finite :=
      Set.finite_iUnion fun k => (Ω k).finite_toSet.image (Sigma.mk k)
    refine ⟨fin.toFinset, fun f hf => ?_⟩
    have supp (k : I) : (M k).coords.Supported s (f k) := by
      rintro ⟨a, y⟩ hy
      exact hf ⟨⟨k, a⟩, y⟩ hy
    choose g hg he using fun k => hΩ k (f k) (supp k)
    refine ⟨g, fun k => ?_, ?_⟩
    · have eq : {τ : (A k).Types | Sigma.mk k τ ∈ fin.toFinset} = ↑(Ω k) := by
        ext τ
        simp only [Set.mem_ofPred_eq, Set.Finite.mem_toFinset, Set.mem_iUnion, Set.mem_image]
        constructor
        · rintro ⟨_, _, h, hmk⟩
          cases hmk
          exact h
        · exact fun h => ⟨k, τ, h, rfl⟩
      rw [eq]
      exact hg k
    · funext y
      rcases y with ⟨⟨k, a⟩, y⟩
      exact congrFun (he k) ⟨a, y⟩

end Components

theorem finiteTypeTransfer : FiniteTypeTransferStatement := by
  intro I D _ _ A B T G U _ _ _ H V _ _ j M N h
  let S := combinedSpectrum M
  let R := fun d => auxiliary (N d).ν (N d).Ψ
  have rows (d : D) : ∃ r : Rows A B T S d (R d), r.orbit = (j d).orbit := by
    choose k hk he using fun y =>
      (mem_eigenSpan_iff (combinedCharacters M) (combinedTransform M) _ _).mp (h d y)
    exact ⟨{ orbit := (j d).orbit, finite := (j d).finite_fibre, coeff := k,
             compatible := hk, evaluate := fun f y => he y f }, rfl⟩
  choose row orbit using rows
  refine ⟨?_, compactTransferReduction A B T S R (combined_allows M) (combined_comparison M)
    (fun d => (N d).injective) (fun d => (N d).comparison) row⟩
  intro s f
  choose g he using fun k => (M k).realize s (f k)
  refine ⟨g, he, fun d y => ?_⟩
  have kept (x : S.Point) (hx : S.label x ∈ s) : S.transform g x = S.transform f x := by
    rcases x with ⟨⟨k, a⟩, y⟩
    change values (data (M k).C) ((M k).Φ (g k)) ⟨a, y⟩ = _
    rw [he k]
    exact values_project_mem _ _ _ _ hx
  have dropped (x : S.Point) (hx : S.label x ∉ s) : S.transform g x = 0 := by
    rcases x with ⟨⟨k, a⟩, y⟩
    change values (data (M k).C) ((M k).Φ (g k)) ⟨a, y⟩ = 0
    rw [he k]
    exact values_project_notMem _ _ _ _ hx
  change (R d).transform (T d g) y =
    if (j d).orbit ((R d).label y) ∈ s then (R d).transform (T d f) y else 0
  erw [← orbit d, (row d).evaluate g y, (row d).evaluate f y]
  split
  · refine Finset.sum_congr rfl fun x hx => ?_
    rw [kept x (by rwa [(row d).compatible y x hx])]
  · refine Finset.sum_eq_zero fun x hx => ?_
    rw [dropped x (by rwa [(row d).compatible y x hx]), mul_zero]

end Langlands.Endoscopy.Archimedean.CompactTransfer
