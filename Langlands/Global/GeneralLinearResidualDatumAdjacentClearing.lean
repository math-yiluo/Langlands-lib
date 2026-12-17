import Langlands.Global.GeneralLinearResidualDatumPermutationConvergence
import Langlands.Global.GeneralLinearResidualDatumAdjacentProducts

/-! # From adjacent intertwining values to inversion products -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open Langlands.GeneralLinear (BlockShape)
open Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairPoles (IsTrivialOnSplitCentre)
open Langlands.Analysis

section Adjacent
variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin n) 𝕜
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin n) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin n) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin n) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
local notation "Ad" => AdelicGroupPoints F G

/-- A one-variable description on an initial half-plane with a possible
simple pole at one after continuation, allowed only if `cond` holds. -/
def HasAdjacentValue (i j : Fin B.length) (cond : Prop) (v : Ad → ℂ) (p : Ad) : Prop :=
  ∃ (r : ℂ → ℂ) (R : ℝ), HasPairClearing r cond ∧ ∀ s : Fin B.length → ℂ,
    R < (s i).re - (s j).re →
    datumPermutationOperator F B (Equiv.swap i j) v s p = r (s i - s j)

end Adjacent

namespace DatumGramContour
attribute [local instance] discreteHeckeGeneralLinearIsAffine discreteHeckeGeneralLinearLocallyOfFiniteType
variable {F : Type} [Field F] [NumberField F] {a b : ℕ}
    (d : Fin b → ℕ) (hd : ∑ i, (d i + 1) = a + 1) (hb : 0 < b)
    (φ : AdelicGL F (a + 1) → ℂ) {α : Type*} (L : Fin b → α)
local notation "N" => (a + 1)
local notation "G" => groupScheme (Fin N) (CommRingCat.of F)
local notation "B" => cuspidalDatumShape d hd
local notation "Ad" => AdelicGroupPoints F G
local notation "X" => (DatumCentreSpace d ×
  IntervalCentreEuclideanSpace (fun _ : Fin b => 1) (fun j => d j + 1))

/-- Only vectors spanned by sufficiently separated earlier outputs need
one-variable control at a length-increasing step. -/
def HasAdjacentClearing : Prop :=
  ∀ (w : Equiv.Perm (Fin b)) (i j : Fin b), i.val + 1 = j.val → w.symm i < w.symm j →
    ∃ A : ℝ, ∀ v ∈ permutationSpan d hd hb φ w A, ∀ p : Ad,
      HasAdjacentValue F ((B).permute w.symm) i j (L (w.symm i) = L (w.symm j)) v p

variable {d hd hb φ L} (C : DatumGramContour F a d hd)
    [CompactSpace (AdeleQuotient F)] {S : ∀ j, CuspidalOperatorRealization F (d j)}

include C in
theorem HasAdjacentClearing.step (H : HasAdjacentClearing d hd hb φ L)
    (hS : ∀ j, IsTrivialOnSplitCentre (S j)) (hφ : IsCuspidalDatumSection d hd S φ)
    (w : Equiv.Perm (Fin b)) (i j : Fin b) (hij : i.val + 1 = j.val) (hw : w.symm i < w.symm j)
    (p : Ad) : IsAdjacentProductStep (singletonParameter d hb) L w i j
      (fun q x => permutationOutput d hd hb φ w x q)
      (fun x => permutationOutput d hd hb φ (Equiv.swap i j * w) x p) := by
  have hv := mem_datumAutomorphicSpace hS hφ
  obtain ⟨A₀, hA₀⟩ := H w i j hij hw
  obtain ⟨A₁, hA₁⟩ := exists_permutationSpan_le hb w hv
  obtain ⟨T, m, q, v, _, hv', he⟩ := C.exists_permutationInterpolation hb w hS hφ (max A₀ A₁)
  choose r R hr hR using fun t => hA₀ (v t) (permutationSpan_anti (le_max_left A₀ A₁) (hv' t)) p
  obtain ⟨A₂, hA₂⟩ := (Set.finite_range R).bddAbove
  obtain ⟨A₃, hA₃⟩ := exists_datumAdjacent_sum_mul F ((B).permute w.symm) hij v
    (fun t => hA₁ (permutationSpan_anti (le_max_right A₀ A₁) (hv' t)))
  obtain ⟨A₄, hA₄⟩ := exists_datumAdjacentCocycle F B w hv hij hw
  let A := max (max T A₂) (max A₃ A₄)
  refine ⟨m, q, r, A, hr, fun x hx => ?_⟩
  let s := singletonParameter d hb x
  have hgap := hx (w.symm i) (w.symm j) hw
  have ht : ∀ l k, l < k → T < x.1.val l - x.1.val k := by
    intro l k hlk
    have h := hx l k hlk
    simp only [singletonParameter, singleton_re] at h
    exact (le_max_left T A₂).trans_lt ((le_max_left _ _).trans_lt h)
  have hh := congrFun (hA₄ s (fun l k hlk =>
    (le_max_right A₃ A₄).trans_lt ((le_max_right _ _).trans_lt (hx l k hlk)))) p
  change permutationOutput d hd hb φ (Equiv.swap i j * w) x p =
    datumPermutationOperator F ((B).permute w.symm) (Equiv.swap i j)
      (permutationOutput d hd hb φ w x) (s ∘ w.symm) p at hh
  rw [he x ht] at hh
  refine hh.trans ?_
  exact hA₃ (s ∘ w.symm)
    ((le_max_left A₃ A₄).trans_lt ((le_max_right _ _).trans_lt hgap))
    (fun t => permutationOutput d hd hb φ w x (q t)) p |>.trans
    (Finset.sum_congr rfl fun t _ => congrArg (_ * ·) (hR t (s ∘ w.symm)
      ((hA₂ (Set.mem_range_self t)).trans_lt ((le_max_right T A₂).trans_lt
        ((le_max_left _ _).trans_lt hgap)))))

theorem HasAdjacentClearing.point (H : HasAdjacentClearing d hd hb φ L)
    (hc : C.HasCorootChart) (hS : ∀ j, IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ) : C.HasPointInversionProducts hc hb φ L := by
  have hv := mem_datumAutomorphicSpace hS hφ
  let f := fun (w : Equiv.Perm (Fin b)) (p : Ad) (x : X) => permutationOutput d hd hb φ w x p
  have h₁ (p : Ad) : ∃ (c : ℂ) (A : ℝ), ∀ x : X,
      (∀ j k, j < k → A < (singletonParameter d hb x j).re - (singletonParameter d hb x k).re) →
      f 1 p x = c := by
    refine ⟨φ (adelicHomeomorph F N p), 0, fun x _ => ?_⟩
    exact congrFun (datumPermutationOperator_one F B _ hv.1 (singletonParameter d hb x)) p
  intro i p
  have he : C.pointIntertwiner φ i p ∘ singletonParameter d hb = f (C.weylSlot hc i) p :=
    funext fun x => (C.datumPermutationOperator_eq_pointIntertwiner hc hv.1 i
      (singletonParameter d hb x) p).symm
  rw [he]
  exact mem_gapProductSpan_of_adjacent (f := f) h₁ (H.step C hS hφ) _ p

theorem HasAdjacentClearing.initial (H : HasAdjacentClearing d hd hb φ L)
    (hc : C.HasCorootChart) (hS : ∀ j, IsTrivialOnSplitCentre (S j))
    (hφ : IsCuspidalDatumSection d hd S φ) : C.HasInitialInversionProducts hc hb φ L :=
  (H.point C hc hS hφ).initial hS hφ

end DatumGramContour
end Langlands.Global.GeneralLinearResidual
