import Langlands.Representation.RealReductive.SplitFaceCoefficientExpansion
import Langlands.Representation.RealReductive.ClosedCartanQuotient
import Langlands.Representation.RealReductive.FaceRayZeroLeviExpansion

/-! # Face expansions for arbitrary zero Levi parameters -/

noncomputable section

open Set
open scoped Classical

namespace Langlands.RealReductive

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

namespace CoefficientExpansion


/-- Assemble expansions at individual parameters with a common degree bound. -/
def ofPointwise {X : Type x} (F : X → CoefficientExpansion P Unit) (d : ℕ)
    (hd : ∀ a, (F a).degreeBound = d) : CoefficientExpansion P X where
  polynomial μ a := (F a).polynomial μ ()
  degreeBound := d
  totalDegree_le μ a := ((F a).totalDegree_le μ ()).trans_eq (hd a)

end CoefficientExpansion

namespace ParabolicPair

open CoefficientExpansion
open private CoefficientExpansion.splitPartExp_zeroLeviSplitInclusion from Langlands.Representation.RealReductive.FaceRayZeroLeviExpansion
open private zeroLeviSplitProjection_of_mem from Langlands.Representation.RealReductive.ZeroLeviMinimalPair

namespace StandardFace

variable (h : P₀.StandardFace P) (hmin : P₀.IsMinimal)

local notation "Q" => P₀.zeroLeviMinimalPair P hmin h.splitPart_le
local notation "L" => zeroLeviSplitInclusion hmin h
local notation "Comp" => (h.activeSimpleRootsᶜ : Set P₀.simpleRestrictedRoots)
local notation "K" => R.maximalCompact × R.maximalCompact
local notation "Args" => R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact
local notation "point[" k "," H "]" => ((k.1 : G) * (P₀.splitPartExp H : G) * (k.2 : G))
local notation "face[" a "," H "]" => ((a.1 : G) * (P.splitPartExp H : G) * (a.2.1 : G) * (a.2.2 : G))

private theorem complementary_nonneg (T : (Q).closedPositiveChamber) (j : Comp) :
    0 ≤ j.val.val (L T.val) := by
  obtain ⟨β, hβ, he⟩ := (P₀.zeroLeviMinimalPositiveRoots P hmin h.splitPart_le j.val.val).mp
    ⟨j.val.property.1, h.mem_vanishingSimpleRoots_iff.mpr j.property⟩
  have hr : P₀.zeroLeviSplitProjection P hmin h.splitPart_le (L T.val) = T.val :=
    zeroLeviSplitProjection_of_mem P₀ P hmin h.splitPart_le T.val
  rw [← he, LinearMap.comp_apply, hr]
  exact T.property β hβ

private theorem split_point (k : K) (H : P.splitPart) (T : P₀.splitPart) :
    point[k, h.inclusion H + T] =
      (k.1 : G) * (P.splitPartExp H : G) * (P₀.splitPartExp T : G) * (k.2 : G) := by
  rw [P₀.splitPartExp_add, Subgroup.coe_mul, ← mul_assoc]
  rfl

include h hmin in
theorem exists_zeroLevi_of_splitProj_eq_zero (T : P₀.splitPart) (ht : P.splitProj (T : 𝔸) = 0) :
    ∃ m : P.zeroLeviSubgroup, (m : G) = (P₀.splitPartExp T : G) := by
  let U : (Q).splitPart := ⟨T, T.property, ht⟩
  exact ⟨((Q).splitPartExp U : P.zeroLeviSubgroup),
    (CoefficientExpansion.splitPartExp_zeroLeviSplitInclusion hmin h U).symm⟩

include h hmin in
private theorem exists_splitRepresentative (a : Args) :
    ∃ (k : K) (T : P₀.splitPart), (∀ j : Comp, 0 ≤ j.val.val T) ∧
      (∀ H : P.splitPart, point[k, h.inclusion H + T] = face[a, H]) ∧
      ∀ (H : P.splitPart) (U : P₀.splitPart), h.inclusion H + U ∈ P₀.openPositiveChamber →
        (a.2.1 : G) = (P₀.splitPartExp U : G) → k = (a.1, a.2.2) ∧ T = U ∧
          ∀ j : Comp, 0 < j.val.val T := by
  have hpos (H : P.splitPart) (T : P₀.splitPart) (ht : h.inclusion H + T ∈ P₀.openPositiveChamber)
      (j : Comp) : 0 < j.val.val T := by
    have he : j.val.val (h.inclusion H) = 0 := h.vanishingSimpleRoot_apply_inclusion
      ⟨j.val, h.mem_vanishingSimpleRoots_iff.mpr j.property⟩ H
    simpa only [map_add, he, zero_add] using ht j.val.val j.val.property.1
  by_cases hm : ∃ (H : P.splitPart) (T : P₀.splitPart), h.inclusion H + T ∈ P₀.openPositiveChamber ∧
      (a.2.1 : G) = (P₀.splitPartExp T : G)
  · obtain ⟨H, T, ht, he⟩ := hm
    refine ⟨(a.1, a.2.2), T, fun j => (hpos H T ht j).le, ?_, ?_⟩
    · intro X
      rw [h.split_point, he]
    · intro X U _ hu
      have heq : P₀.splitPartExp T = P₀.splitPartExp U := Subtype.ext (he.symm.trans hu)
      exact ⟨rfl, by simpa only [P₀.splitCoord_splitPartExp] using congrArg P₀.splitCoord heq,
        hpos H T ht⟩
  obtain ⟨⟨k₁, T, k₂⟩, he⟩ := ((Q).closedCartanQuotient
    (P₀.zeroLeviMinimalPair_isMinimal P hmin h.splitPart_le)).2.surjective a.2.1
  refine ⟨(a.1 * P.zeroLeviCompactMap k₁, P.zeroLeviCompactMap k₂ * a.2.2), L T.val,
    h.complementary_nonneg hmin T, ?_, fun H U hu he' => (hm ⟨H, U, hu, he'⟩).elim⟩
  intro H
  have hc : (P.zeroLeviCompactMap k₁ : G) * (P.splitPartExp H : G) =
      (P.splitPartExp H : G) * (P.zeroLeviCompactMap k₁ : G) :=
    congrArg (fun z : P.leviSubgroup => (z : G)) (P.commute_splitPartExp
      ⟨(P.zeroLeviCompactMap k₁ : G), k₁.val.property.1⟩ H).eq
  have he' : (a.2.1 : G) = (P.zeroLeviCompactMap k₁ : G) *
      (P₀.splitPartExp (L T.val) : G) * (P.zeroLeviCompactMap k₂ : G) := by
    rw [← he, CoefficientExpansion.splitPartExp_zeroLeviSplitInclusion]
    rfl
  rw [h.split_point, he']
  simp only [Subgroup.coe_mul, mul_assoc]
  rw [← mul_assoc (P.zeroLeviCompactMap k₁ : G) (P.splitPartExp H : G), hc, mul_assoc]

include h hmin in
private theorem exists_pointwiseFaceExpansion {f : G → ℂ}
    (hR : R.IsInnerType) (hz : IsEnvelopingCenterFiniteFunction R f)
    (hK : IsKBifiniteFunction R f) {E₀ : CoefficientExpansion P₀ K}
    (hE₀ : E₀.IsChamberExpansion f) (hlead : E₀.HasFiniteLeadingExponents) (a : Args) :
    ∃ E : CoefficientExpansion P Unit, E.degreeBound = E₀.degreeBound ∧
      E.exponents ⊆ h.restrictExponent '' E₀.exponents ∧
      (∀ (H : P.splitPart) (U : P₀.splitPart), h.inclusion H + U ∈ P₀.openPositiveChamber →
        (a.2.1 : G) = (P₀.splitPartExp U : G) → ∀ μ : P.ComplexDual,
        HasSum (fun ν : {ν // h.restrictExponent ν = μ} =>
          E₀.term ν.val (a.1, a.2.2) (h.inclusion H + U)) (E.term μ () H)) ∧
      ∃ b : ℝ, 0 ≤ b ∧ ∀ H : P.splitPart, (∀ α ∈ P.positiveRoots, b < α H) →
        Summable (fun μ => ‖E.term μ () H‖) ∧
        HasSum (fun μ => E.term μ () H) (f (face[a, H])) := by
  let I := ULift.{u} (Fin (Module.finrank ℝ P₀.centralSplitRange))
  let e : Module.Basis I ℝ P₀.centralSplitRange :=
    (Module.finBasis ℝ P₀.centralSplitRange).reindex Equiv.ulift.symm
  obtain ⟨k, T, ht, he, hf⟩ := h.exists_splitRepresentative hmin a
  obtain ⟨E, hd, hs, hF, b, hb, hv⟩ :=
    h.exists_splitFaceCoefficientExpansion hmin e hR hz hK hE₀ hlead k T ht
  refine ⟨E, hd, hs, ?_, b, hb, fun H hH => ?_⟩
  · intro H U hu hm μ
    obtain ⟨hk, htu, ht'⟩ := hf H U hu hm
    rw [← hk, ← htu]
    exact hF ht' H μ
  · rw [← he H]
    exact hv H hH

include h hmin in
/-- The face expansion and the exact sum over each restriction fiber on the
open chamber, with support contained in the restricted chamber support. -/
theorem exists_zeroLeviFaceExpansion {f : G → ℂ}
    (hR : R.IsInnerType) (hz : IsEnvelopingCenterFiniteFunction R f)
    (hK : IsKBifiniteFunction R f) {E₀ : CoefficientExpansion P₀ K}
    (hE₀ : E₀.IsChamberExpansion f) (hlead : E₀.HasFiniteLeadingExponents) :
    ∃ E : CoefficientExpansion P Args, E.IsFaceExpansion f ∧
      E.exponents ⊆ h.restrictExponent '' E₀.exponents ∧
      ∀ (H : P.splitPart) (T : P₀.splitPart), h.inclusion H + T ∈ P₀.openPositiveChamber →
      ∀ (k₁ k₂ : R.maximalCompact) (m : P.zeroLeviSubgroup),
        (m : G) = (P₀.splitPartExp T : G) → ∀ μ : P.ComplexDual,
        HasSum (fun ν : {ν // h.restrictExponent ν = μ} =>
          E₀.term ν.val (k₁, k₂) (h.inclusion H + T)) (E.term μ (k₁, m, k₂) H) := by
  choose F hd hs hf hv using h.exists_pointwiseFaceExpansion hmin hR hz hK hE₀ hlead
  refine ⟨ofPointwise F E₀.degreeBound hd, fun k₁ m k₂ => hv (k₁, m, k₂), ?_,
    fun H T ht k₁ k₂ m hm μ => hf (k₁, m, k₂) H T ht hm μ⟩
  rintro μ ⟨a, H, hn⟩
  exact hs a ⟨(), H, hn⟩

end StandardFace
end ParabolicPair
end Langlands.RealReductive
