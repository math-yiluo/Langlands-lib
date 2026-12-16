import Langlands.Representation.RealReductive.CompactRootWallChambers
import Langlands.Representation.RealReductive.AdjacentCharacterDifference
import Langlands.Representation.RealReductive.CartanLeviClassGeometry

/-! # Character support on Cartans of the inducing split rank -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Filter
open scoped Classical ContDiff Manifold Topology
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {b h t : LieSubalgebra ℝ R.lieAlgebra}

/-- Among θ-stable Cartans of the same split rank as `h`, only the
conjugacy class of `h` can support nonzero regular character values. -/
def HasEqualRankCartanSupport (R : RealReductiveGroup A G) (h : LieSubalgebra ℝ R.lieAlgebra)
    (Θ : R.zeroGroup → ℂ) : Prop :=
  ∀ b, R.IsThetaStableCartan b → R.splitRank h = R.splitRank b →
    (¬ ∃ x : G, R.conjSubalgebra x b = h) → ∀ y : R.cartanSubgroup b, R.IsRegular (y : G) → Θ y = 0

namespace RealCartanRootTriple
variable {α : b →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple b α)
  (hb : R.IsThetaStableCartan b) (hα : R.IsRealCartanRoot b α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hb.1))
local notation "k" => P.inverseCayleyCartan (And.left hb)

include ht in
theorem splitRank_eq_one_of_inverse_compact : R.splitRank b = 1 := by
  have he : (k).toSubmodule ⊓ R.pSpace = ⊥ := eq_bot_iff.mpr fun X hX =>
    Submodule.disjoint_def.mp R.isCompl_realKAlgebra_pSpace.disjoint X (ht.2 hX.1) hX.2
  rw [splitRank, ← P.finrank_inverseCayleyCartan_splitPart hb, he,
    R.lieSplitComponent_eq_bot_of_isCompactCartan ht, finrank_bot, zero_add, Nat.sub_zero]
end RealCartanRootTriple

variable [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {Θ Θ₁ Θ₂ : R.zeroGroup → ℂ}

set_option maxHeartbeats 1200000 in
omit [MeasurableSpace G] [BorelSpace G] in
/-- The inducing sum is empty on a different Cartan class at equal split rank. -/
theorem hasEqualRankCartanSupport_of_induction (hR : R.IsConnectedRealPoints) (h₀ : R.zeroGroup = ⊤)
    (hh : R.IsThetaStableCartan h) (Q : ParabolicPair R)
    (hQ : Q.splitPart = (h.toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype)
    {δ : HilbertRepresentation.{v,i} Q.zeroLeviSubgroup} {ν : Q.ComplexDual} (hd : Q.IsBasicData δ ν)
    {μM : Measure Q.zeroLevi.zeroGroup} [μM.IsHaarMeasure]
    {χM : Q.zeroLevi.splitComponent →* ℂˣ} {Θδ : Q.zeroLevi.zeroGroup → ℂ}
    (hδ : IsRegularCharacterFunction (R := Q.zeroLevi) δ χM μM Θδ)
    (hΘ : IsRegularCharacterFunction (R := R) (Q.normalizedInduction δ ν) 1 μ Θ) :
    R.HasEqualRankCartanSupport h Θ := by
  intro b hb he hnc y hy
  obtain ⟨J,hJ,c,hc⟩ := Q.exists_isCartanLeviFamily hR h₀ hb
  have hχ : ∀ (a : R.splitComponent) (x : (Q.normalizedInduction δ ν).Space),
      (Q.normalizedInduction δ ν).action (a : G) x =
        (↑(((1 : R.splitComponent →* ℂˣ) a)⁻¹) : ℂ) • x := by
    intro a x
    rw [R.splitComponent_coe_eq_one h₀ R.isInnerType_of_connectedSpace a, map_one]
    simp
  have hD := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr hy)).ne'
  apply (mul_eq_zero.mp _).resolve_left hD
  rw [hc.inducedCartanCharacter_eq_sum hR h₀ hb hd hδ hχ hΘ y hy]
  apply Finset.sum_eq_zero
  intro j _
  obtain ⟨x,hx,_⟩ := (splitRank_le_and_conj_of_conj_mem_levi hR hb hh Q hQ hy
    (c j) (hc.1 j y)).2 he
  exact (hnc ⟨x,hx⟩).elim

namespace RealCartanRootTriple
open private localDensity_one from Langlands.Representation.RealReductive.CayleyAdjacentCharacters
variable {α : b →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple b α)
  (hb : R.IsThetaStableCartan b) (hα : R.IsRealCartanRoot b α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hb.1))
local notation "C" => P.inverseCayleyCartan (And.left hb)
variable {S : Finset ((P.inverseCayleyCartan hb.1) →ₗ[ℝ] ℂ)}
  {β lam : (P.inverseCayleyCartan hb.1) →ₗ[ℝ] ℂ}
  {π : HilbertRepresentation.{v,i} G} {δ₁ δ₂ : HilbertRepresentation.{v,w} G}
local notation "Δ₁" => ((insert β S : Finset _) : Set (C →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (C →ₗ[ℝ] ℂ))

include hα in
set_option maxHeartbeats 800000 in
/-- On another one-step Cartan with this compact inverse, both the induced
character and the sum of limits vanish on the positive tubes. Density and
reflection give equality everywhere on the regular set of that Cartan. -/
theorem vanishesOnRegularCartan_of_not_conj (hh : R.IsThetaStableCartan h)
    (hr : R.splitRank h = 1) (hf : R.IsCompactPartKernel h β)
    (hnc : ¬ ∃ x : G, R.conjSubalgebra x b = h) (hR : R.IsConnectedRealPoints)
    (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries C lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries C lam Δ₂ δ₂)
    (hΘ : IsRegularCharacterFunction (R := R) π 1 μ Θ)
    (hΘ₁ : IsRegularCharacterFunction (R := R) δ₁ 1 μ Θ₁)
    (hΘ₂ : IsRegularCharacterFunction (R := R) δ₂ 1 μ Θ₂)
    (hs : R.HasEqualRankCartanSupport h Θ)
    (hc : ∀ g : R.zeroGroup, (g : G) ∈ R.compactCartanSubgroup C → R.IsRegular (g : G) →
      Θ g = 0 ∧ Θ₁ g + Θ₂ g = 0) :
    let e := (R.fullSliceEquiv (R.zeroGroup_eq_top_of_isCompactCartan ht)).symm
    R.VanishesOnRegularCartan b (Θ ∘ e - Θ₁ ∘ e - Θ₂ ∘ e) := by
  let := R.t2Space
  let := R.secondCountableTopology
  let : Finite (R.compactWeylGroup C) := R.finite_compactWeylGroup (compactCartanExponential R) ht
  let : Fintype (R.compactWeylGroup C) := Fintype.ofFinite _
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan ht
  have hv : P.HasAdjacentWallValues hb ht Θ Θ₁ Θ₂ := by
    refine ⟨hc, fun y hy => ?_⟩
    have hu := P.adjacentLimitWall_zero_of_not_conj hb hα ht hh hf hnc hR hβ hn h₁ h₂
      (localDensity_one h₀ hΘ₁) (localDensity_one h₀ hΘ₂) hy
    filter_upwards [hu, P.eventually_regular_wallCartanPoint hb hα hy ht] with z hz hz'
    intro t ht'
    exact (hs b hb (hr.trans (P.splitRank_eq_one_of_inverse_compact hb ht).symm) hnc
      _ (hz' t ht')).trans (hz t ht').symm
  have ha : R.IsRoot C (P.inverseCayleyRoot hb.1) := (P.inverseCayleyRoot_isNoncompact hb).1.1.1
  obtain ⟨T,_,_,hp,hm⟩ := exists_adjacent_positiveSystems ht ha
  intro e g hg hfix
  let y : R.cartanSubgroup b := ⟨e g, R.mem_cartanSubgroup.mpr hfix⟩
  have he := P.eq_add_of_hasAdjacentWallValues hb hα ht (P.corootGenerator_inverseCayleyRoot hb ht)
    hp hm hR hΘ hΘ₁ hΘ₂ hv y hg
  change Θ y - Θ₁ y - Θ₂ y = 0
  rw [sub_sub, he, sub_self]

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup
