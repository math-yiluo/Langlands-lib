import Langlands.Ngo.KostantSection
import Langlands.Ngo.PrincipalHeightProof
import Langlands.Algebra.GradedSl2SplittingProof
import Langlands.GroupScheme.Lie.ScalarExtensionBracket
import Langlands.GroupScheme.Lie.FiniteDimensional

/-! # Transversality of the Kostant slice over test algebras -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Ngo

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

private theorem lower_plus_highest (h : PrincipalGradingStatement.{u})
    (hc : GoodCharacteristic k p.base) (n : ℤ) (x : Additive (lieKernel G k))
    (hx : x ∈ principalGrade p n) :
    ∃ y ∈ principalGrade p (n + 1), ∃ z ∈ principalCentralizer p,
      ⁅principalMinus p, y⁆ + z = x := by
  let := p.isConnectedReductive.smooth
  have hg := (h k G p hc).2.2.1
  have hc' : ringChar k = 0 ∨ 2 * (coxeterBound p.base - 1) < ringChar k :=
    hc.imp_right fun _ => by omega
  rcases le_or_gt 0 n with hn | hn
  · rw [← (hg.splitting hc' hn).1] at hx
    obtain ⟨_, ⟨y, hy, rfl⟩, z, hz, he⟩ := Submodule.mem_sup.mp hx
    exact ⟨y, hy, z, hz.2, he⟩
  · have he := hg.reverse.map_raise_eq hc' (show 0 ≤ -(n + 1) by omega)
    rw [neg_neg, show -(-(n + 1) + 1) = n by omega] at he
    rw [← he] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨y, hy, 0, Submodule.zero_mem _, add_zero _⟩

variable {A : Type u} [CommRing A] [Algebra k A]

set_option maxHeartbeats 1000000 in
/-- At each point of the slice, the adjoint orbit directions and the directions of the
slice span the full Lie algebra. The decomposition holds over any test algebra. -/
theorem kostant_transverse (h : PrincipalGradingStatement.{u})
    (hc : GoodCharacteristic k p.base) {ξ : Additive (lieKernel G A)}
    (hξ : InKostantSlice p ξ) (v : Additive (lieKernel G A)) :
    ∃ y z : Additive (lieKernel G A),
      z ∈ Submodule.span A (lieKernelMapLinear G (Algebra.ofId k A) ''
        (principalCentralizer p : Set _)) ∧ ⁅y, ξ⁆ + z = v := by
  let := p.isConnectedReductive.smooth
  let φ := lieKernelMapLinear G (Algebra.ofId k A)
  let C := Submodule.span A (φ '' (principalCentralizer p : Set _))
  let W := LinearMap.range (LieAlgebra.ad A _ ξ) ⊔ C
  have hg := (h k G p hc).2.2.1
  have hc' : ringChar k = 0 ∨ 2 * (coxeterBound p.base - 1) < ringChar k :=
    hc.imp_right fun _ => by omega
  have step (n : ℤ) (ih : ∀ m > n, ∀ x ∈ principalGrade p m, φ x ∈ W)
      (x : Additive (lieKernel G k)) (hx : x ∈ principalGrade p n) : φ x ∈ W := by
    obtain ⟨y, hy, z, hz, rfl⟩ := lower_plus_highest p h hc n x hx
    have herror : ⁅ξ - φ (principalMinus p), φ y⁆ ∈ W := by
      change ξ - φ (principalMinus p) ∈ C at hξ
      generalize ξ - φ (principalMinus p) = w at hξ ⊢
      induction hξ using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨u, hu, rfl⟩ := hw
        change u ∈ principalCentralizer p at hu
        rw [principalCentralizer, hg.ker_raise_eq_iSup hc'] at hu
        refine Submodule.iSup_induction _ (motive := fun a => ⁅φ a, φ y⁆ ∈ W) hu ?_ ?_ ?_
        · intro j a ha
          rw [show ⁅φ a, φ y⁆ = φ ⁅a, y⁆ from (Lie.lieKernelMapLinear_lie _ _ _).symm]
          exact ih (j + (n + 1) : ℤ) (by omega) _ (lie_mem_principalGrade p ha.1 hy)
        · rw [map_zero, zero_lie]; exact W.zero_mem
        · intro a b ha hb
          rw [map_add, add_lie]
          exact W.add_mem ha hb
      | zero => rw [zero_lie]; exact W.zero_mem
      | add a b _ _ ha hb => rw [add_lie]; exact W.add_mem ha hb
      | smul r a _ ha => rw [smul_lie]; exact W.smul_mem r ha
    rw [sub_lie] at herror
    rw [map_add, show φ ⁅principalMinus p, y⁆ = ⁅φ (principalMinus p), φ y⁆ from
      Lie.lieKernelMapLinear_lie _ _ _]
    have hy' : ⁅ξ, φ y⁆ ∈ W := Submodule.mem_sup_left ⟨φ y, rfl⟩
    exact W.add_mem (by simpa only [sub_sub_cancel] using W.sub_mem hy' herror)
      (Submodule.mem_sup_right (Submodule.subset_span ⟨z, hz, rfl⟩))
  have hall : ∀ n : ℤ, ∀ x ∈ principalGrade p n, φ x ∈ W := by
    intro n
    induction n using WellFounded.induction (measure (fun j : ℤ =>
      ((coxeterBound p.base : ℤ) + 1 - j).toNat)).wf with
    | h n ih =>
      by_cases hn : (coxeterBound p.base : ℤ) < n
      · rw [hg.bounded n (by omega)]
        intro x hx
        rw [show x = 0 from hx, map_zero]
        exact W.zero_mem
      · exact step n fun m hm => ih m (show ((coxeterBound p.base : ℤ) + 1 - m).toNat <
          ((coxeterBound p.base : ℤ) + 1 - n).toNat by omega)
  have hv : v ∈ W := by
    obtain ⟨t, rfl⟩ := (Lie.kernelScalarExtension G A).surjective v
    induction t using TensorProduct.inductionOn with
    | add a b ha hb => rw [map_add]; exact W.add_mem ha hb
    | tmul a x =>
      rw [Lie.kernelScalarExtension_tmul]
      apply W.smul_mem
      have hx : x ∈ iSup (principalGrade p) := by rw [hg.total]; exact Submodule.mem_top
      refine Submodule.iSup_induction _ (motive := fun y => φ y ∈ W) hx hall ?_ ?_
      · rw [map_zero]; exact W.zero_mem
      · intro u w hu hw; rw [map_add]; exact W.add_mem hu hw
  obtain ⟨_, ⟨y, rfl⟩, z, hz, rfl⟩ := Submodule.mem_sup.mp hv
  exact ⟨-y, z, hz, by rw [neg_lie, lie_skew]; rfl⟩

end Langlands.Ngo
