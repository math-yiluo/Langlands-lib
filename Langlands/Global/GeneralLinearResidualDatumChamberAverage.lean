import Langlands.Global.GeneralLinearResidualDatumOrderedPairs
import Langlands.Global.GeneralLinearResidualDatumInversionContinuation

/-! # Agreement with the Levi average in independent block coordinates -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3600000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.GeneralLinear
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open CuspidalPairPoles (IsTrivialOnSplitCentre)

section Permutation
variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin n) 𝕜
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin n) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin n) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin n) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
local notation "Ad" => AdelicGroupPoints F G

private theorem adjacent_gap_congr {i j : Fin B.length} (hij : i.val + 1 = j.val)
    {φ : Ad → ℂ} (hφ : φ ∈ datumAutomorphicSpace F B) {s t : Fin B.length → ℂ}
    (he : s i - s j = t i - t j) :
    datumPermutationOperator F B (Equiv.swap i j) φ s =
      datumPermutationOperator F B (Equiv.swap i j) φ t := by
  have h : i.val + 1 < B.length := hij.symm ▸ j.isLt
  have hj : j = ⟨i.val + 1, h⟩ := Fin.ext hij.symm
  rw [hj] at he ⊢
  exact datumPermutationOperator_adjacent_congr F B i.val h hφ he

/-- On the far chamber the whole permutation operator depends only on
differences of the source exponents. -/
theorem exists_datumPermutationOperator_gap_congr {φ : Ad → ℂ} (hφ : φ ∈ datumAutomorphicSpace F B)
    (w : Equiv.Perm (Fin B.length)) :
    ∃ A : ℝ, ∀ s t : Fin B.length → ℂ, (∀ i j, i < j → A < (s i).re - (s j).re) →
      (∀ i j, s i - s j = t i - t j) →
      datumPermutationOperator F B w φ s = datumPermutationOperator F B w φ t := by
  induction w using WellFounded.induction (measure (fun u => permutationInversionCount B.length u)).wf with
  | h w ih =>
    by_cases hw : w = 1
    · subst w
      exact ⟨0,fun s t _ _ => (datumPermutationOperator_one F B φ hφ.1 s).trans
        (datumPermutationOperator_one F B φ hφ.1 t).symm⟩
    obtain ⟨i,j,hij,hlt⟩ := PositiveSpherical.exists_adjacent_descent (inv_ne_one.mpr hw)
    let v := Equiv.swap i j * w
    have hv : v.symm i < v.symm j := by
      change v⁻¹ i < v⁻¹ j
      simpa only [v, mul_inv_rev, Equiv.swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right] using hlt
    have hvw : permutationInversionCount B.length v < permutationInversionCount B.length w := by
      have hlen := permutationInversionCount_mul_simpleReflection hij.symm hlt
      rw [← permutationInversionCount_inv v, ← permutationInversionCount_inv w, ← hlen]
      unfold v
      rw [mul_inv_rev, Equiv.swap_inv]
      exact Nat.lt_succ_self _
    obtain ⟨A,hA⟩ := ih v hvw
    obtain ⟨R,hR⟩ := exists_datumAdjacentCocycle F B v hφ hij.symm hv
    obtain ⟨T,hT⟩ := exists_datumPermutationConverges F B v hφ
    refine ⟨max A (max R T), fun s t hs he => ?_⟩
    have hc (a b) (hab : a < b) := (le_max_right A _).trans_lt (hs a b hab)
    have hr (a b) (hab : a < b) := (le_max_left R T).trans_lt (hc a b hab)
    have ht (a b) (hab : a < b) : R < (t a).re - (t b).re := by
      rw [← Complex.sub_re, ← he, Complex.sub_re]
      exact hr a b hab
    have ha := (hT s fun p hp => (le_max_right R T).trans_lt
      (hc _ _ ((mem_permutationInversions_iff _ _ _).mp hp).1)).2
    rw [show w = Equiv.swap i j * v by simp [v, ← mul_assoc], hR s hr, hR t ht,
      ← hA s t (fun a b h => (le_max_left _ _).trans_lt (hs a b h)) he]
    exact adjacent_gap_congr F (B.permute v.symm) hij.symm ha (he _ _)

end Permutation

variable {α : Type*} {b : ℕ} {L : Fin b → α}
local notation "Z" => (Fin b → ℂ)

theorem inversionProductSpan.gap_congr {w : Equiv.Perm (Fin b)} {f : Z → ℂ}
    (hf : f ∈ inversionProductSpan L w) {s t : Z} (he : ∀ i j, s i - s j = t i - t j) : f s = f t := by
  induction hf using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨r,_,rfl⟩ := h
    exact Finset.prod_congr rfl fun p _ => congrArg (r p) (he _ _)
  | zero => rfl
  | add _ _ _ _ hf hg => exact congrArg₂ (· + ·) hf hg
  | smul c _ _ h => exact congrArg (c • ·) h

private theorem centre_gaps (d : Fin b → ℕ) (hb : 0 < b) (x : Fin b → ℝ) :
    ∃ u : DatumCentreSpace d, ∀ i j, x i - x j = u.val i - u.val j := by
  let w := fun i => ((d i + 1 : ℕ) : ℝ)
  have h : 0 < ∑ i, w i := Finset.sum_pos' (fun i _ => by unfold w; positivity)
    ⟨⟨0,hb⟩, Finset.mem_univ _, by unfold w; positivity⟩
  let c := (∑ i, w i * x i) / ∑ i, w i
  refine ⟨⟨fun i => x i - c, ?_⟩,fun i j => by dsimp; ring⟩
  rw [LinearMap.mem_ker, intervalCentreForm_apply]
  simp only [one_mul, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  exact sub_eq_zero.mpr (mul_div_cancel₀ _ h.ne').symm

namespace DatumGramContour
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {F : Type} [Field F] [NumberField F] {a : ℕ} {d : Fin b → ℕ}
    {hd : ∑ i, (d i + 1) = a + 1} (C : DatumGramContour F a d hd)
local notation "B" => cuspidalDatumShape d hd

/-- The coefficients agree with the actual Levi averages on a full
chamber of sufficiently separated, independent block parameters. -/
def HasChamberAverage (φ : AdelicGL F (a + 1) → ℂ) (g : Fin C.l → Z → ℂ) : Prop :=
  ∃ A : ℝ, ∀ s : Z, (∀ i j, i < j → A < (s i).re - (s j).re) → ∀ i,
    g i s = C.leviAverage φ i (datumBlockParameter F B s)

variable {C} {φ : AdelicGL F (a + 1) → ℂ} {hc : C.HasCorootChart} {hb : 0 < b}

theorem HasInitialInversionProducts.chamber [CompactSpace (AdeleQuotient F)]
    {S : ∀ j, CuspidalOperatorRealization F (d j)} (H : C.HasInitialInversionProducts hc hb φ L)
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ) :
    ∃ g R, C.IsInversionContinuation hc hb φ L g R ∧ C.HasChamberAverage φ g := by
  have hv := mem_datumAutomorphicSpace hS hφ
  choose f hf A hA using H
  choose T hT using fun i => exists_datumPermutationOperator_gap_congr F B hv (C.weylSlot hc i)
  obtain ⟨M,hM⟩ := (Set.finite_range fun i => max (A i) (T i)).bddAbove
  obtain ⟨g,R,U,hR,he⟩ := exists_inversionNumerator_of_gapClearing (C := C) (hc := hc)
    (L := L) (f := f) fun i => admitsGapClearing_of_mem_inversionProductSpan (hf i)
  have hav : C.HasChamberAverage φ g := by
    refine ⟨max U M,fun s hs i => ?_⟩
    obtain ⟨u,hu⟩ := centre_gaps d hb (fun j => (s j).re)
    obtain ⟨x,hx⟩ := centre_gaps d hb (fun j => (s j).im)
    have hgap (j k) : s j - s k = datumCentrePoint d u x j - datumCentrePoint d u x k := by
      apply Complex.ext <;> simp [datumCentrePoint,hu,hx]
    have hmax (j k) (h : j < k) := (hM (Set.mem_range_self i)).trans_lt
      ((le_max_right U M).trans_lt (hs j k h))
    have ha (j k) (h : j < k) : A i < u.val j - u.val k := by
      rw [← hu]; exact (le_max_left _ _).trans_lt (hmax j k h)
    have hp := hT i s (datumCentrePoint d u x)
      (fun j k h => (le_max_right _ _).trans_lt (hmax j k h)) hgap
    have hop : (fun p => C.pointIntertwiner φ i p s) =
        (fun p => C.pointIntertwiner φ i p (datumCentrePoint d u x)) := by
      funext p
      rw [← C.datumPermutationOperator_eq_pointIntertwiner hc hv.1,
        ← C.datumPermutationOperator_eq_pointIntertwiner hc hv.1, hp]
    have hav : C.leviAverage φ i (datumBlockParameter F B s) =
        C.leviAverage φ i (datumBlockParameter F B (datumCentrePoint d u x)) := by
      unfold pointIntertwiner at hop
      unfold leviAverage
      dsimp only at hop ⊢
      apply congrArg ((C.scale : ℂ) * ·)
      apply MeasureTheory.integral_congr_ae
      filter_upwards with k
      exact congrArg (fun op =>
        (GeneralLinearStandardFamily.family F (a + 1)).inducingLeviPairingAt
          (GeneralLinearStandardFamily.blockIndex F (a + 1) B) op
          (φ ∘ adelicHomeomorph F (a + 1)) k.val) hop
    rw [he s (fun j k h => (le_max_left _ _).trans_lt (hs j k h)),
      inversionProductSpan.gap_congr (hf i) hgap, ← datumSingletonChart_parameter d hb,
      hA i u ha, hav,
      ← C.point_centrePoint, initialPlaneCoefficient, LinearEquiv.symm_apply_apply]
    rfl
  obtain ⟨D,hD⟩ := hav
  refine ⟨g,R,⟨hR,D,fun u hu i v => ?_⟩,D,hD⟩
  obtain ⟨x,rfl⟩ := (datumSingletonEquiv d).surjective v
  rw [hD _ (by intro j k hjk; rw [singleton_re, singleton_re]; exact hu j k hjk),
    datumSingletonChart_parameter, ← C.point_centrePoint, initialPlaneCoefficient,
    LinearEquiv.symm_apply_apply]
  rfl

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
