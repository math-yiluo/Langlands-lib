import Langlands.Representation.RealReductive.CompactCartanShiftedAlternation
import Langlands.Representation.RealReductive.CompactNumeratorCharacter

/-! # The finite compact Weyl numerator as a signed orbit -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

open FormalCharacter AddMonoidAlgebra Langlands.Algebra.HarishChandra Langlands.Archimedean Module
open private compactNumerator_upper from Langlands.Representation.RealReductive.CompactNumeratorCharacter

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱)
  {Δ : Set (𝔱 →ₗ[ℝ] ℂ)} (hd : R.IsPositiveSystem 𝔱 Δ)
  {V : Type w} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {d : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V} {σ : Representation ℂ R.maximalCompact V}

local notation "M" => (𝔱 →ₗ[ℝ] ℂ)
local notation "W" => R.compactWeylGroup 𝔱
local notation "H" => R.compactCartanKHighestWeightSpace ht Δ d
local notation "S" => R.compactPositiveRootsFinset ht hd
local notation "P" => R.compactCartanWeightPairing 𝔱 ht
local notation "r" => rho (R.compactPositiveRoots Δ)

include hd in
/-- In a finite-dimensional irreducible compact Lie algebra representation,
a nonzero highest weight space is a line. -/
theorem finrank_compactCartanKHighestWeightSpace (hi : IsIrreducibleLieRepresentation d)
    {ν : M} (hn : H ν ≠ ⊥) : finrank ℂ (H ν) = 1 := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hn
  refine finrank_eq_one_iff'.mpr ⟨⟨x, hx⟩, fun h => hx0 (congrArg Subtype.val h), ?_⟩
  intro y
  by_cases hy : y.val = 0
  · exact ⟨0, by rw [zero_smul]; exact Subtype.ext hy.symm⟩
  obtain ⟨e, he, heq⟩ := R.exists_equiv_of_matching_compactCartanKHighestWeight ht hd d d
    hi hi hx0 hy hx y.property
  let := hi.1
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue e.toLinearMap
  have htop : Module.End.eigenspace e.toLinearMap c = ⊤ := by
    apply (hi.2 _ ?_).resolve_left hc
    intro X v hv
    rw [Module.End.mem_eigenspace_iff] at hv ⊢
    exact (heq X v).trans ((congrArg (d X) hv).trans (map_smul (d X) c v))
  have heig : e.toLinearMap x = c • x := Module.End.mem_eigenspace_iff.mp (by rw [htop]; exact Submodule.mem_top)
  exact ⟨c, Subtype.ext (heig.symm.trans he)⟩

variable [ConnectedSpace G]
  {I : Type*} [Fintype I] (b : Basis I ℂ V) (wt : I → 𝔱 →ₗ[ℝ] ℂ)
  (hb : ∀ i, b i ∈ R.compactCartanKWeightSpace ht d (wt i))

include hd hb in
private theorem compactHighest_norm_lt (hi : IsIrreducibleLieRepresentation d)
    {ν μ : M} (hν : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν)
    (hμ : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ μ)
    (hn : H ν ≠ ⊥) (hm : H μ ≠ ⊥) (hne : ν ≠ μ) :
    P (ν + r) (ν + r) < P (μ + r) (μ + r) := by
  apply R.compactNumerator_norm_lt ht hν.2 hμ.2 hne
  apply compactNumerator_upper R ht hd b wt hb hi _ (R.compactNumerator_positive ht hd hν.1) hm
  rw [R.compactNumerator_coeff ht b wt hb, Ne, Nat.cast_eq_zero, Submodule.finrank_eq_zero]
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hn
  exact (Submodule.ne_bot_iff _).mpr ⟨x, (R.mem_compactCartanKWeightSpace_iff_complex ht).mpr
    ((R.mem_compactCartanKHighestWeightSpace ht).mp hx).1, hx0⟩

include hd in
/-- Two dominant integral highest weights of the same irreducible compact
representation agree. -/
theorem compactHighest_unique (hi : IsIrreducibleLieRepresentation d)
    {ν μ : M} (hν : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν)
    (hμ : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ μ)
    (hn : H ν ≠ ⊥) (hm : H μ ≠ ⊥) : ν = μ := by
  obtain ⟨J, _, a, β, ha⟩ := R.exists_compactNumerator_basis ht hd hi
  by_contra he
  exact (R.compactHighest_norm_lt ht hd a β ha hi hν hμ hn hm he).not_ge
    (R.compactHighest_norm_lt ht hd a β ha hi hμ hν hm hn (Ne.symm he)).le

/-- The signed orbit numerator in the group algebra, with the half sum
subtracted after Weyl translation. -/
def compactSignedNumerator (Δ : Set M) [Fintype W] (ν : M) : AddMonoidAlgebra ℂ M :=
  ∑ s : W, single (R.compactShiftedWeyl ht Δ s ν) (R.compactWeylSign ht s : ℂ)

include hd hb in
/-- The formal character of an irreducible compact module times the compact
Weyl denominator is the signed orbit of its dominant integral highest weight. -/
theorem compactNumerator_eq_signed [Fintype W] (hσ : R.IsKTypeDifferential σ d)
    (hi : IsIrreducibleLieRepresentation d) {ν : M}
    (hν : R.IsCompactCartanDominantIntegralWeight 𝔱 Δ ν) (hn : H ν ≠ ⊥) :
    denom S * charSum wt = R.compactSignedNumerator ht Δ ν := by
  apply R.eq_signed_compactShiftedWeyl_sum ht hd _ _ _ hν
  · rw [R.compactNumerator_dominant ht hd b wt hb hσ hi hν,
      R.finrank_compactCartanKHighestWeightSpace ht hd hi hn, Nat.cast_one]
  · intro μ hμ hc
    rw [R.compactNumerator_dominant ht hd b wt hb hσ hi hμ, Ne, Nat.cast_eq_zero,
      Submodule.finrank_eq_zero] at hc
    exact R.compactHighest_unique ht hd hi hμ hν hc hn
  · apply R.compactNumerator_integral ht hd
    intro μ hμ
    apply hσ.isAnalyticallyIntegral_of_weight ht
    rwa [R.compactNumerator_coeff ht b wt hb, Ne, Nat.cast_eq_zero, Submodule.finrank_eq_zero] at hμ
  · intro α ha
    apply R.compactNumerator_reflect ht hd ha
    intro μ
    rw [R.compactNumerator_coeff ht b wt hb, R.compactNumerator_coeff ht b wt hb,
      R.finrank_compactCartanKWeightSpace_reflect ht hσ ha.1.2]

end Langlands.RealReductive.RealReductiveGroup
