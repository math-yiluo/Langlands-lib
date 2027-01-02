import Langlands.Representation.RealReductive.CayleyInversionTests

/-! # Bounding the number of split actions by the reflection count -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.LinearLieGroup
open scoped Classical Langlands.RealReductive
namespace Langlands.RealReductive.ParabolicPair
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {S : ParabolicPair R}
set_option maxHeartbeats 2000000
namespace SeriesCartan
variable {ρ : HilbertRepresentation.{v,w} S.zeroLeviSubgroup} (T : S.SeriesCartan ρ)
  (ν : S.ComplexDual) (B : Subgroup (S.splitPart ≃ₗ[ℝ] S.splitPart)) [Fintype B]

/-- Each split action fixes the trace dual and lifts to a compact normalizer
fixing the series vector and preserving the compact Cartan character. -/
def HasSeriesLifts (χ : R.cartanCompactPart T.h →* ℂˣ) : Prop :=
  ∀ b : B, b.val (S.imaginaryTraceDual ν) = S.imaginaryTraceDual ν ∧
    ∃ g : S.weylNormalizer, S.weylAction g⁻¹ = b.val.toLinearMap ∧
      ∃ hg : R.conjSubalgebra (g : G) T.h = T.h, cartanAdjoint hg T.X = T.X ∧
        ∀ c c' : R.cartanCompactPart T.h,
          (g : G) * ((c : R.zeroGroup) : G) * (g : G)⁻¹ = ((c' : R.zeroGroup) : G) → χ c' = χ c

theorem fixed_orbitSum (b : B) (H : S.splitPart) :
    b.val (∑ c : B, c.val H) = ∑ c : B, c.val H := by
  rw [map_sum]
  exact Fintype.sum_equiv (Equiv.mulLeft b) _ _ (fun c => rfl)

theorem cartanAdjoint_split {g : S.weylNormalizer} (hg : R.conjSubalgebra (g : G) T.h = T.h)
    (H : S.splitPart) : cartanAdjoint hg (S.splitInCartan T.hS H) =
      S.splitInCartan T.hS (S.weylAction g⁻¹ H) := by
  apply Subtype.ext
  apply Subtype.ext
  change _ = (S.weylAction g⁻¹ H : A)
  rw [S.coe_weylAction,Subgroup.coe_inv,inv_inv,R.ad_apply]
  rfl

variable {T ν B} {χ : R.cartanCompactPart T.h →* ℂˣ}

theorem HasSeriesLifts.mem_reflectionActions (hl : T.HasSeriesLifts ν B χ)
    (hp : T.HasInversionParity ν B χ) (hI : R.IsInnerType) (b : B) :
    b.val.toLinearMap ∈ (T.vanishingFamily (orbitTests ν B) (hp.odd.even T.hh)).reflectionActions ρ χ := by
  obtain ⟨hd,g,he,hg,hx,hc⟩ := hl b
  have hf (Z) (hz : Z ∈ T.testVectors (orbitTests ν B)) : cartanAdjoint hg Z = Z := by
    rcases hz with rfl | ⟨H,hH,rfl⟩
    · exact hx
    rw [T.cartanAdjoint_split hg,he]
    apply congrArg (S.splitInCartan T.hS)
    rcases hH with rfl | hH
    · exact hd
    · rw [Set.mem_singleton_iff] at hH
      rw [hH]
      exact fixed_orbitSum B b S.regularElement
  exact ⟨g,he,hc,_,T.actsByCorootReflections_of_fixed _ (hp.odd.even T.hh) hI hg hf,
    fun i _ => hp.relative i⟩

theorem HasSeriesLifts.card_le (hl : T.HasSeriesLifts ν B χ)
    (hp : T.HasInversionParity ν B χ) (hR : R.IsConnectedRealPoints) :
    Nat.card B ≤ Nat.card ((T.vanishingFamily (orbitTests ν B) (hp.odd.even T.hh)).reflectionActions ρ χ) := by
  let F := T.vanishingFamily (orbitTests ν B) (hp.odd.even T.hh)
  have hpos : 0 < Nat.card (F.reflectionActions ρ χ) := by
    rw [F.card_reflectionActions ρ χ hR (T.odd_vanishingFamily hp.odd)]
    exact Nat.card_pos
  let : Finite (F.reflectionActions ρ χ) := (Nat.card_pos_iff.mp hpos).2
  let f : B → F.reflectionActions ρ χ := fun b =>
    ⟨_,hl.mem_reflectionActions hp (connectedRealPointsInnerType _ _ R hR) b⟩
  apply Nat.card_le_card_of_injective f
  intro b c he
  apply Subtype.ext
  apply LinearEquiv.ext
  intro H
  exact congrArg (fun x : F.reflectionActions ρ χ => x.val H) he

/-- A commutant bound by a finite group of split actions gives the full
transformed decomposition under the lift and singular inversion conditions. -/
theorem hasCayleyDecomposition_of_splitActions (hR : R.IsConnectedRealPoints)
    (hd : S.zeroLevi.IsIrreducibleDiscreteSeries ρ) (hν : ∀ X, (ν X).re = 0)
    (hl : T.HasSeriesLifts ν B χ) (hp : T.HasInversionParity ν B χ)
    (hb : Module.finrank ℂ (S.normalizedInduction ρ ν).commutant ≤ Nat.card B) :
    S.HasCayleyDecomposition ρ ν := by
  exact T.hasCayleyDecomposition_of_reflectionActions ν hR hd hν (U := orbitTests ν B)
    (Set.mem_insert _ _) hp.odd (hb.trans (hl.card_le hp hR))

end SeriesCartan
end Langlands.RealReductive.ParabolicPair
