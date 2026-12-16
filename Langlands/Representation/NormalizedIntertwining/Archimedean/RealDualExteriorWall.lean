import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorSingleton

/-! # Excluding a repeated upper endpoint in length two -/
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean
open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair Langlands.RealReductive
open Langlands.GeneralLinear Langlands.Automorphic.ComplexPlaceParameter
open Langlands.LocalFactor.Archimedean Langlands.Classification.SegmentProductCuspidalEmbedding
open HighestStep SingleTranslation
attribute [local instance 100] LieRing.ofAssociativeRing
open private SingleTranslation.simpleBlock from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealSingleSegmentHead

/-- A centered segment presentation by rank-two discrete series has maximal
kernel among proper stable subspaces. -/
theorem centeredSegmentHeadMap {k : ℕ} {δ : Block ℝ 2} {J : Block ℝ (k+1+(k+1))}
    (hδ : δ.IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem δ t)
    (hJ : IsSegmentQuotient J δ k (by decide) (Nat.mul_two _) (-(k : ℝ)/2)) :
    ∃ q : (descending k δ).Space →ₗ[ℂ] J.KFinite,
      RealSegmentHeadMap (Y := descending k δ) (L := realBlockPairModule J) q := by
  let R := repeatedShape k 2 (by decide) (Nat.mul_two (k+1))
  let τ : Blocks ℝ R := fun _ => δ
  let s : Fin R.length → ℂ := fun i => ((-(k : ℝ)/2 + k - (i : ℕ) : ℝ) : ℂ)
  have hs : Antitone fun i => (s i).re := by
    intro i j h
    simp only [s,Complex.ofReal_re]
    exact sub_le_sub_left (Nat.cast_le.mpr (show i.val ≤ j.val from h)) _
  have hτ : ∀ i, (τ i).IsIrreducibleAdmissible ∧
      ∃ t, IsDiscreteSeriesBlock realParameterSystem (τ i) t := fun _ => hδ
  obtain ⟨hj,q,hq,sq⟩ := hJ
  have hi : (descending k δ).Intertwines (realBlockPairModule J) q := by
    obtain ⟨hk,hl⟩ := mem_coefficientIntertwiners.mp hq
    exact ⟨fun u x => hk _ x,fun A x => hl _ x⟩
  obtain ⟨T,ht,hirr,π,hπ,hcomp⟩ := realDecreasingQuotientHead
    (Y := realBlockPairModule J) hτ hs q hi sq hj.1.1
  have hker : LinearMap.ker π = ⊥ := by
    refine ((SingleTranslation.simpleBlock J hj).2 _ ?_ ?_).resolve_right ?_
    · intro g x hx
      rw [LinearMap.mem_ker,hπ.1.1,LinearMap.mem_ker.mp hx,map_zero]
    · intro A x hx
      change π ((realBlockPairModule J).lieAction A x) = 0
      rw [hπ.1.2,LinearMap.mem_ker.mp hx,map_zero]
    · have : Nontrivial (realReversalImage T).Space := hirr.1
      exact mt LinearMap.ker_eq_top.mp (LinearMap.ne_zero_of_surjective hπ.2.1)
  refine ⟨q,hi,sq,?_⟩
  intro U hk hl hu x hx
  apply LinearMap.ker_eq_bot.mp hker
  rw [map_zero,← LinearMap.comp_apply,hcomp]
  exact (realReversalImage_head hτ hs ht).2.2.2 U hk hl hu hx

/-- The two upper entries occur first in ascending order. -/
def doubleWallExponents (u v : ℂ) : Fin 4 → ℂ := ![u-1/2,u+1/2,v+1/2,v-1/2]

/-- A triangular functional on the standard module, invariant under the first
lower root, with adjacent upper entries. -/
def DoubleWallFunctional (X : ModuleRep.{0,0,0} (glReal 4).harishChandraPair) (u v : ℂ) : Prop :=
  ∃ p : Module.Dual ℂ X.Space, p ≠ 0 ∧
    (∀ i x, p (realUnits X.lieAction i i x) = (doubleWallExponents u v i + rho 4 i) * p x) ∧
    (∀ i j, i < j → ∀ x, p (realUnits X.lieAction i j x) = 0) ∧
    (∀ x, p (realUnits X.lieAction 1 0 x) = 0)

private theorem wall_count {r : ℕ} {u v : ℂ} (h : v.re ≤ u.re - 2) (c : ℂ)
    (f : Fin r → Fin 4) (hf : (∃ k, f k = 1) → ∃ k, f k = 0) :
    let z := u+c+1/2-1
    ¬ ({z} + {z} : Multiset ℂ) ≤
      (List.ofFn (exteriorShift (doubleWallExponents u v) c f) : Multiset ℂ) := by
  classical
  intro z he
  let a := exteriorShift (doubleWallExponents u v) c f
  have h2 : z ≠ a 2 := by
    apply ne_of_apply_ne Complex.re
    change (u+c+1/2-1).re ≠ (v+1/2+c - if ∃ k, f k = 2 then 1 else 0).re
    split <;> simp only [Complex.sub_re,Complex.add_re,Complex.div_ofNat_re,Complex.one_re,
      Complex.zero_re] <;> linarith
  have h3 : z ≠ a 3 := by
    apply ne_of_apply_ne Complex.re
    change (u+c+1/2-1).re ≠ (v-1/2+c - if ∃ k, f k = 3 then 1 else 0).re
    split <;> simp only [Complex.sub_re,Complex.add_re,Complex.div_ofNat_re,Complex.one_re,
      Complex.zero_re] <;> linarith
  have h01 : z ≠ a 0 ∨ z ≠ a 1 := by
    by_cases hs : ∃ k, f k = 1
    · left
      change u+c+1/2-1 ≠ u-1/2+c - if ∃ k, f k = 0 then 1 else 0
      rw [ite_eq_left (hf hs)]
      apply ne_of_apply_ne Complex.re
      simp only [Complex.sub_re,Complex.add_re,Complex.div_ofNat_re,Complex.one_re]
      linarith
    · right
      change u+c+1/2-1 ≠ u+1/2+c - if ∃ k, f k = 1 then 1 else 0
      rw [ite_eq_right hs]
      apply ne_of_apply_ne Complex.re
      simp only [Complex.sub_re,Complex.add_re,Complex.div_ofNat_re,Complex.one_re,Complex.zero_re]
      linarith
  change _ ≤ (List.ofFn a : Multiset ℂ) at he
  rw [ofFn_multiset_eq_sum,Fin.sum_univ_four] at he
  have hc := Multiset.count_le_of_le z he
  simp only [Multiset.count_add,Multiset.count_singleton_self] at hc
  simp only [Multiset.count_singleton,ite_eq_right h2,ite_eq_right h3] at hc
  rcases h01 with h0|h1
  · rw [ite_eq_right h0] at hc
    split_ifs at hc <;> contradiction
  · rw [ite_eq_right h1] at hc
    split_ifs at hc <;> contradiction

private theorem wall_of_head {X : ModuleRep.{0,0,0} (glReal 4).harishChandraPair}
    {J : Block ℝ 4} {u v c : ℂ} (h : v.re ≤ u.re - 2) (hp : DoubleWallFunctional X u v)
    (hhead : ∃ q : X.Space →ₗ[ℂ] J.KFinite, RealSegmentHeadMap (Y := X) (L := realBlockPairModule J) q)
    (r : ℕ) (a : Fin 4 → ℂ) (ha : DualExteriorSupport J r c a) :
    ¬ ({u+c+1/2-1} + {u+c+1/2-1} : Multiset ℂ) ≤ (List.ofFn a : Multiset ℂ) := by
  obtain ⟨p,hp,hd,hu,hl⟩ := hp
  obtain ⟨q,hq⟩ := hhead
  obtain ⟨f,_,he,hf⟩ := realDualExteriorHead X J q p
    (doubleWallExponents u v) hq hp hd hu r c a ha
  rw [he]
  exact wall_count h c f (hf 1 0 (by decide) hl)

/-- The first lower-root equation on the descending induction suffices to
control every degree of the dual exterior tensor on its length-two head. -/
def RealDualExteriorWall : Prop :=
  ∀ (δ : Block ℝ 2) (u v c : ℂ),
    (δ.IsIrreducibleAdmissible ∧ ∃ t, IsDiscreteSeriesBlock realParameterSystem δ t) →
    v.re ≤ u.re - 2 → DoubleWallFunctional (descending 1 δ) u v → DualExteriorDoubleWall δ c (u+c)

#check RealDualExteriorWall

theorem realDualExteriorWall : RealDualExteriorWall := by
  intro δ u v c hδ h hp J hJ
  exact wall_of_head (J := J) (c := c) h hp
    (centeredSegmentHeadMap (k := 1) (J := J) hδ (by rw [Nat.cast_one]; exact hJ))

end Langlands.NormalizedIntertwining.Archimedean
