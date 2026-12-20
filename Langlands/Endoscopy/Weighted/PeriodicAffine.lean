import Langlands.Endoscopy.Weighted.PeriodicFrobenius
import Langlands.Endoscopy.Weighted.PeriodicIntegers
import Langlands.GroupScheme.Lie.GroupAlgebraCoordinates

/-! # Periodic points of an affine group scheme over local integers -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Unramified
open _root_.AlgebraicGeometry Langlands.BaseChange.Unitary Langlands.LocalGalois.Separable
open Langlands.LocalGalois.Separable.UnramifiedCompletion ValuativeRel Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj

universe u

section Coordinates
variable {R : CommRingCat.{u}} (G : GroupScheme (Spec R)) [IsAffineHom G.X.hom]
    {A B : Type u} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (hf : Function.Injective f)

include hf in
theorem injective_affine :
    Function.Injective (affineMap G f) := by
  intro x y h
  have he := congrArg (pointCoordinates G) h
  rw [pointCoordinates_naturality, pointCoordinates_naturality] at he
  exact (pointCoordinates G).injective (AlgHom.ext fun a => hf (DFunLike.congr_fun he a))

include hf in
theorem descend_affine (y : AffinePoints G B)
    (hy : ∀ c, pointCoordinates G y c ∈ f.range) : y ∈ Set.range (affineMap G f) := by
  let e := AlgEquiv.ofInjective f hf
  let g := (pointCoordinates G y).codRestrict f.range hy
  refine ⟨(pointCoordinates G).symm (e.symm.toAlgHom.comp g), (pointCoordinates G).injective ?_⟩
  rw [pointCoordinates_naturality, Equiv.apply_symm_apply]
  exact AlgHom.ext fun c => congrArg Subtype.val (e.apply_symm_apply (g c))

end Coordinates

private theorem common_period {X Y : Type*} (F : Y → Y) (f : X → Y)
    (h : ∀ x, f x ∈ Function.periodicPts F) (s : Finset X) :
    ∃ n : ℕ, 0 < n ∧ ∀ x ∈ s, Function.IsPeriodicPt F n (f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, Nat.one_pos, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨m, hm, ha⟩ := Function.mem_periodicPts.mp (h a)
    obtain ⟨n, hn, hs⟩ := ih
    refine ⟨m * n, Nat.mul_pos hm hn, ?_⟩
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact ha.mul_const n
    · exact (hs x hx).const_mul m

variable (K : Type u) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (G : GroupScheme (Spec (CommRingCat.of 𝒪[K])))
    [IsAffineHom G.X.hom]

local instance : Algebra 𝒪[K] (fixedFieldIntegers K) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation K) (vA := fixedFieldValuation K)

theorem frobenius_coordinates (y : AffinePoints G (Integers K)) (n : ℕ) (c : coordinateAlgebra G) :
    pointCoordinates G ((integralPointArithmeticFrobenius K G ^ n) y) c =
      ((arithmeticFrobenius K).toRingEquiv ^ n) (pointCoordinates G y c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', pow_succ', RingAut.mul_apply, ← ih]
    exact DFunLike.congr_fun (pointCoordinates_naturality G (arithmeticFrobenius K).toAlgHom
      ((integralPointArithmeticFrobenius K G ^ n) y)) c

theorem descend_periodic (y : AffinePoints G (Integers K)) {n : ℕ} (hn : 0 < n)
    (hy : (integralPointArithmeticFrobenius K G ^ n) y = y) :
    y ∈ Set.range (affineMap G (integerToCompletion K)) := by
  refine descend_affine G _ (completion_injective K) y ?_
  intro c
  apply mem_range_of_fixed K hn
  rw [← frobenius_coordinates, hy]

variable [LocallyOfFiniteType G.X.hom]

theorem completion_periodic (x : AffinePoints G (fixedFieldIntegers K)) :
    affineMap G (integerToCompletion K) x ∈ periodicSubgroup (integralPointArithmeticFrobenius K G) := by
  let y := affineMap G (integerToCompletion K) x
  have : Algebra.FiniteType (CommRingCat.of 𝒪[K]) (coordinateAlgebra G) :=
    coordinateAlgebraFiniteType G
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := CommRingCat.of 𝒪[K]) (A := coordinateAlgebra G)
  have h (c : coordinateAlgebra G) : pointCoordinates G y c ∈
      Function.periodicPts (arithmeticFrobenius K).toRingEquiv := by
    unfold y
    rw [pointCoordinates_naturality, AlgHom.comp_apply]
    obtain ⟨m, hm, he⟩ := fixed_of_integer K (pointCoordinates G x c)
    rw [RingAut.coe_pow] at he
    exact Function.mk_mem_periodicPts hm he
  obtain ⟨n, hn, hh⟩ := common_period _ _ h s
  refine Function.mk_mem_periodicPts hn ?_
  change (integralPointArithmeticFrobenius K G ^ n) y = y
  refine (pointCoordinates G).injective (AlgHom.ext_of_adjoin_eq_top hs ?_)
  intro c hc
  rw [frobenius_coordinates, RingAut.coe_pow]
  exact (hh c hc).eq

/-- Completion identifies integral points over the maximal unramified
extension with periodic integral points over its completion. -/
def completionPointsEquiv : AffinePoints G (fixedFieldIntegers K) ≃*
    periodicSubgroup (integralPointArithmeticFrobenius K G) := by
  let f := (affineMap G (integerToCompletion K)).codRestrict _ (completion_periodic K G)
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y h
    exact injective_affine G _ (completion_injective K)
      (congrArg Subtype.val h)
  · intro y
    obtain ⟨n, hn, hy⟩ := Function.mem_periodicPts.mp (show y.val ∈
      Function.periodicPts (integralPointArithmeticFrobenius K G) from y.property)
    obtain ⟨x, hx⟩ := descend_periodic K G y.val hn hy.eq
    exact ⟨x, Subtype.ext hx⟩

theorem completionPointsEquiv_val (x : AffinePoints G (fixedFieldIntegers K)) :
    (completionPointsEquiv K G x).val = affineMap G (integerToCompletion K) x := rfl

end Langlands.Endoscopy.Weighted.Unramified
