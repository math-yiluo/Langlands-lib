import Langlands.Stabilization.Global.HeckeUniformSpherical
import Langlands.Stabilization.Spectral.OutsideLevels
import Langlands.TraceFormula.Ordinary.OutsideCommutativity

/-! # Uniformity of spherical action from the outside Hecke algebra -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3200
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Analysis Langlands.Shimura Langlands.Archimedean
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.Ordinary
open Langlands.Stabilization.Spectral

namespace Langlands.Stabilization.Global

universe z

namespace UniformSpherical


private theorem groups {F : Type} [Field F] [NumberField F] {X : HeckeStage F}
    {S : Finset (Place F)} {σ : HeckeData.Symmetries F X.G} (B : X.D.ProductAt σ S)
    (hi : ∀ v, Sum.inl v ∈ S) (hk : ∀ v ∉ finitePlacesIn S, B.K v = X.U.K v) :
    awayKernel F X.G S = awayPoints F X.G (finitePlacesIn S) ∧
      B.unitSubgroup = CanonicalSelectedTrace.outside (G := X.G) X.U.K (finitePlacesIn S) := by
  have he : awayKernel F X.G S = awayPoints F X.G (finitePlacesIn S) := by
    ext x
    rw [mem_awayKernel, mem_awayPoints]
    constructor
    · intro h
      refine ⟨?_, fun p hp => h (.inr p) (Finset.mem_preimage.mp hp)⟩
      apply (InfiniteAdelicGroupPoints.completions F X.G).injective
      rw [map_one]
      funext v
      rw [InfiniteAdelicGroupPoints.completions_apply, ← atInfinitePlace_eq_atPlace_infinite]
      exact h (.inl v) (hi v)
    · rintro ⟨hinf, hp⟩ (v | p) hv
      · change atInfinitePlace F X.G v x = 1
        rw [atInfinitePlace_eq_atPlace_infinite, hinf, map_one]
      exact hp p (Finset.mem_preimage.mpr hv)
  refine ⟨he, ?_⟩
  ext x
  change (x ∈ awayKernel F X.G S ∧ ∀ p ∉ finitePlacesIn S, atPlace F X.G (.inr p) x ∈ B.K p) ↔ _
  rw [he, mem_awayPoints]
  constructor
  · rintro ⟨⟨h₁,h₂⟩,h₃⟩
    exact ⟨h₁,h₂,fun p hp => hk p hp ▸ h₃ p hp⟩
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨h₁,h₂⟩,fun p hp => (hk p hp).symm ▸ h₃ p hp⟩

variable {F : Type} [Field F] [NumberField F] {X : HeckeStage F}

private theorem levels (h : HeckeOutsideHaarStatement) (hx : X.D.X = ⊥)
    {S : Finset (Place F)} {σ : HeckeData.Symmetries F X.G} (B : X.D.ProductAt σ S)
    (hi : ∀ v, Sum.inl v ∈ S) (hk : ∀ v ∉ finitePlacesIn S, B.K v = X.U.K v) :
    ∃ L : AdelicLevels F X.G, L.L = X.U.K := by
  obtain ⟨he, hg⟩ := groups B hi hk
  obtain ⟨_, hc, ho, hm, _⟩ := h B hx
  let A := awayPoints F X.G (finitePlacesIn S)
  let J := B.unitSubgroup.comap A.subtype
  have hclosed : IsClosed (A : Set (AdelicGroupPoints F X.G)) := by
    unfold A
    rw [← awaySubgroup_eq_awayPoints]
    exact isClosed_awaySubgroup _ _ _
  have hj : IsOpen (J : Set A) := by
    have eq : (J : Set A) = Subtype.val ⁻¹' Function.support
        (X.D.outsideValue B.K (finitePlacesIn S)) := by
      ext x
      change (x.val ∈ awayKernel F X.G S ∧ ∀ p ∉ finitePlacesIn S,
        atPlace F X.G (.inr p) x.val ∈ B.K p) ↔ x.val ∈ Function.support _
      rw [he, hm x.val, and_iff_right x.property]
    rw [eq]
    exact ho.preimage continuous_subtype_val
  have hjc : IsCompact (J : Set A) := hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hc
  let K : CompactOpenLevel A := ⟨⟨J, hj⟩, hjc⟩
  have hh : K.subgroup.map A.subtype = CanonicalSelectedTrace.outside (G := X.G) X.U.K
      (finitePlacesIn S) := by
    rw [← hg]
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hy
      exact ⟨⟨x, by unfold A; rw [← he]; exact hy.1⟩, hy, rfl⟩
  exact ⟨AdelicLevels.ofOutside X.U.K X.U.compact K hh, rfl⟩

private theorem scalar [LocallyOfFiniteType X.G.X.hom]
    (L : AdelicLevels F X.G) (hl : L.L = X.U.K) (T : Finset (FinitePlace F))
    (ht : OutsideAlgebra.SphericalOff L T)
    {M : HaarData (AdelicGroupPoints F X.G)} {Q : Submodule ℂ (AdelicGroupPoints F X.G → ℂ)}
    (R : TestAction.{z} M Q) (hir : IsTopologicallyIrreducible R.π) (hu : R.PreservesInner) :
    ∃ c, HasSphericalCharacter R.algebraic (CanonicalSelectedTrace.outside (G := X.G) X.U.K T)
      (awayPoints F X.G T) c ⊤ := by
  have hclosed : IsClosed (awayPoints F X.G T : Set (AdelicGroupPoints F X.G)) := by
    rw [← awaySubgroup_eq_awayPoints]
    exact isClosed_awaySubgroup _ _ _
  let : LocallyCompactSpace (awayPoints F X.G T) := hclosed.locallyCompactSpace
  have : Nontrivial R.V := hir.1
  have hp : IsIrreducibleSubrepresentation R.algebraic ⊤ :=
    ⟨isClosed_univ, top_ne_bot, fun _ _ _ => trivial, fun W _ => hir.2 W⟩
  rw [← hl, ← L.away_eq T]
  by_cases hv : ∃ x ∈ (⊤ : Submodule ℂ R.V), x ≠ 0 ∧
      ∀ k ∈ (L.away T).subgroup.map (awayPoints F X.G T).subtype, R.algebraic k x = x
  · obtain ⟨χ, hχ⟩ := exists_awayCharacter (awayPoints F X.G T) Measure.haar (L.away T)
      R.algebraic hu (awayPoints_generates T) (OutsideAlgebra.commutative L T ht) hp hv
    exact ⟨_, (hasSphericalCharacter_iff_away _ (L.away T) R.algebraic χ ⊤).mpr hχ⟩
  · refine ⟨0, ?_⟩
    intro g _ s _ v hv' hfix
    have he : v = 0 := Classical.byContradiction fun hn => hv ⟨v, hv', hn, hfix⟩
    simp [he]

end UniformSpherical

open UniformSpherical in
theorem heckeUniformSpherical : HeckeUniformSphericalStatement.{z} := by
  intro h F _ _ X _ hG hx
  by_cases hex : ∃ (S : Finset (Place F)) (σ : HeckeData.Symmetries F X.G)
      (B : X.D.ProductAt σ S), (∀ v, Sum.inl v ∈ S) ∧
        (∀ v ∉ finitePlacesIn S, B.K v = X.U.K v)
  · obtain ⟨S₀, σ₀, B₀, hi₀, hk₀⟩ := hex
    obtain ⟨L, hl⟩ := levels h hx B₀ hi₀ hk₀
    obtain ⟨T, ht⟩ := OutsideAlgebra.exists_sphericalOff L hG
    refine ⟨X.V ∪ T, Finset.subset_union_left, ?_⟩
    intro S σ B hi hs hk M Q R hir hu
    obtain ⟨he, hg⟩ := groups B hi hk
    rw [hg, he]
    exact scalar L hl _ (OutsideAlgebra.SphericalOff.mono L ht (Finset.subset_union_right.trans hs))
      R hir hu
  · refine ⟨X.V, le_rfl, ?_⟩
    intro S σ B hi _ hk
    exact (hex ⟨S, σ, B, hi, hk⟩).elim

end Langlands.Stabilization.Global
