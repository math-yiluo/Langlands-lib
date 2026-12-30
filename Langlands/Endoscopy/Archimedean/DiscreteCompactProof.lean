import Langlands.Endoscopy.Archimedean.DiscreteCompact
import Langlands.Representation.RealReductive.CompactCartanBoundedRootSums
import Langlands.Representation.RealReductive.CompactCartanRhoDominance
import Langlands.Representation.RealReductive.CompactCartanTranslationSpectrum
import Langlands.Representation.RealReductive.DiscreteSeriesLowestKTypeProof
import Mathlib.Data.Set.Finite.Powerset

noncomputable section

open MeasureTheory Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup

set_option autoImplicit false

namespace Langlands.Endoscopy.Archimedean

attribute [local instance 100] LieRing.ofAssociativeRing
open private compactHighestWeightSpace_eq from
  Langlands.Representation.RealReductive.FullSliceRegularSeed

universe u v w

namespace DiscreteCompact

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (S : RealReductiveGroup 𝔸 G) {𝔱 : LieSubalgebra ℝ S.lieAlgebra}
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

private theorem nonneg (ht : S.IsCompactCartan 𝔱) (hd : S.IsPositiveSystem 𝔱 Δ)
    (lam : 𝔱 →ₗ[ℝ] ℂ) (he : S.positiveRootsOfForm 𝔱 lam = Δ) :
    0 ≤ (lam (S.corootVector 𝔱 (2 • rho Δ))).im := by
  change 0 ≤ S.rootPairing 𝔱 lam (2 • rho Δ)
  rw [S.rootPairing_comm ht.2, ← S.rootPairingLeft_apply,
    ← S.sum_positiveRootsFinset_eq_two_rho ht hd, map_sum]
  apply Finset.sum_nonneg
  intro α hα
  rw [S.rootPairingLeft_apply, S.rootPairing_comm ht.2]
  have ha : α ∈ S.positiveRootsOfForm 𝔱 lam := he.symm ▸ (S.mem_positiveRootsFinset ht hd).mp hα
  exact ha.2.le

private theorem finite_chamber (ht : S.IsCompactCartan 𝔱) (hd : S.IsPositiveSystem 𝔱 Δ)
    (ν : 𝔱 →ₗ[ℝ] ℂ) :
    {lam | S.positiveRootsOfForm 𝔱 lam = Δ ∧
      ∃ l : List (𝔱 →ₗ[ℝ] ℂ), (∀ α ∈ l, α ∈ Δ) ∧
        ν = lam + rho Δ - (2 : ℝ) • rho (S.compactPositiveRoots Δ) + l.sum}.Finite := by
  let X := S.corootVector 𝔱 (2 • rho Δ)
  have hp : ∀ α ∈ Δ, 0 < (α X).im := by
    intro α hα
    change 0 < S.rootPairing 𝔱 α (2 • rho Δ)
    rw [S.rootPairing_comm ht.2]
    exact S.isStrictlyDominant_two_rho ht hd α hα
  let c := ν - rho Δ + (2 : ℝ) • rho (S.compactPositiveRoots Δ)
  refine ((S.finite_boundedRootSums ht hd hp (c X).im).image (fun β => c - β)).subset ?_
  rintro lam ⟨he, l, hl, hν⟩
  have hc : c = lam + l.sum := by unfold c; rw [hν]; abel
  refine ⟨l.sum, ⟨?_, l, hl, rfl⟩, sub_eq_iff_eq_add.mpr hc⟩
  rw [hc, LinearMap.add_apply, Complex.add_im]
  exact le_add_of_nonneg_left (nonneg S ht hd lam he)

private theorem finite_parameters (ht : S.IsCompactCartan 𝔱)
    (F : Set (𝔱 →ₗ[ℝ] ℂ)) (hF : F.Finite) :
    {lam | S.IsRegularParameter 𝔱 lam ∧ ∃ ν ∈ F,
      let Δ := S.positiveRootsOfForm 𝔱 lam
      ∃ l : List (𝔱 →ₗ[ℝ] ℂ), (∀ α ∈ l, α ∈ Δ) ∧
        ν = lam + rho Δ - (2 : ℝ) • rho (S.compactPositiveRoots Δ) + l.sum}.Finite := by
  have h := compactCartanCharacterData S 𝔱 ht
  have hsys : {Δ | S.IsPositiveSystem 𝔱 Δ}.Finite :=
    h.2.2.1.powerset.subset fun _ hd _ hα => IsPositiveSystem.isRoot S 𝔱 hd hα
  refine (hsys.biUnion fun Δ hd => hF.biUnion fun ν _ => finite_chamber S ht hd ν).subset ?_
  rintro lam ⟨hr, ν, hν, hl⟩
  exact Set.mem_biUnion (h.2.2.2.1 lam hr) (Set.mem_biUnion hν ⟨rfl, hl⟩)

end DiscreteCompact

set_option maxHeartbeats 1200000 in
theorem discreteCompact : DiscreteCompactStatement.{u,v,w} := by
  classical
  intro 𝔸 _ _ _ _ _ G _ _ _ R hR hconn S _ _ μ hμ 𝔱 ht F hF occurs
  let Λ := {lam | ∃ π, occurs lam π}
  have hΛ : Λ.Finite := by
    refine (DiscreteCompact.finite_parameters S ht F hF).subset ?_
    rintro lam ⟨π, hπ, ρ, d, hHC, ν, hν, hn⟩
    refine ⟨hπ.2.2.1, ν, hν, ?_⟩
    refine (discreteSeriesLowestKType R hR hconn μ hμ 𝔱 lam π hπ ρ d hHC).2 ν ?_
    rw [compactHighestWeightSpace_eq]
    exact hn
  let _ := hΛ.fintype
  have hrep : ∀ lam : Λ, ∃ π, occurs lam.val π := fun lam => lam.property
  choose rep hrep using hrep
  refine ⟨hΛ, Set.range rep, Set.finite_range rep, ?_, ?_⟩
  · rintro _ ⟨lam, rfl⟩
    exact ⟨_, hrep lam⟩
  intro lam π ho
  let a : Λ := ⟨lam, π, ho⟩
  refine ⟨rep a, Set.mem_range_self a, ?_⟩
  have he := (discreteSeriesParametrization.{u,v,w} R hR hconn μ hμ 𝔱 ht).2.2.1
  exact (he lam lam π (rep a) ho.1 (hrep a).1).mpr
    ((he lam lam π π ho.1 ho.1).mp ⟨ContinuousLinearEquiv.refl ℂ _, fun _ _ => rfl⟩)

end Langlands.Endoscopy.Archimedean
