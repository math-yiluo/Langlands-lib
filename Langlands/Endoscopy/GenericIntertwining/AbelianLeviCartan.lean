import Langlands.Representation.RealReductive.CartanLeviWeylRepresentatives
import Langlands.Representation.RealReductive.CartanMaximalAbelian
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof
import Langlands.Representation.RealReductive.ZeroGroupIdentityComponentCompactCentreProof
import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.InducedSplitCentralAction
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # The Cartan subgroup of an abelian Levi and its characters -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open scoped Langlands.RealReductive
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} (P : ParabolicPair R)

local notation "L" => P.leviSubgroup

variable (hc : ∀ x y : P.leviSubgroup, x * y = y * x)

include hc in
theorem adjoint_abelianLevi (g : L) (X : P.leviGroup.lieAlgebra) :
    P.leviGroup.adjoint g X = X :=
  P.leviGroup.adjoint_eq_self_of_mem_center (Subgroup.mem_center_iff.mpr fun y => hc y g) X

include hc in
theorem discriminant_abelianLevi (x : L) :
    P.leviGroup.weylDiscriminant x = P.leviGroup.weylDiscriminant 1 := by
  have had : P.leviGroup.adjoint x = P.leviGroup.adjoint 1 :=
    LinearEquiv.ext fun X => (P.adjoint_abelianLevi hc _ X).trans (P.adjoint_abelianLevi hc _ X).symm
  unfold RealReductiveGroup.weylDiscriminant RealReductiveGroup.weylDiscriminantCoefficients
  rw [had]

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace in
include hc in
private theorem commute_abelianLeviLie {X Y : A} (hX : X ∈ P.leviLie) (hY : Y ∈ P.leviLie) :
    X * Y = Y * X := by
  let x : P.leviGroup.lieAlgebra := ⟨X, P.mem_leviGroup_lieAlgebra.mpr hX⟩
  let y : P.leviGroup.lieAlgebra := ⟨Y, P.mem_leviGroup_lieAlgebra.mpr hY⟩
  have hd := P.leviGroup.hasDerivAt_adjoint_exp_smul_apply x y 0
  simp only [P.adjoint_abelianLevi hc] at hd
  have hz : ⁅x,y⁆ = 0 := hd.unique (hasDerivAt_const _ y)
  exact sub_eq_zero.mp (congrArg (fun Z : P.leviGroup.lieAlgebra => (Z : A)) hz)

/-- The full centralizer algebra of the split part in the ambient Lie algebra. -/
def leviCartanAlgebra : LieSubalgebra ℝ R.lieAlgebra where
  toSubmodule := P.leviLie.comap R.lieAlgebra.toSubmodule.subtype
  lie_mem' hx hy := P.lie_mem_leviLie hx hy

local notation "T" => P.leviCartanAlgebra

include hc in
theorem thetaStable_abelianLevi : R.IsThetaStableCartan T := by
  have hd (X : R.lieAlgebra) (hx : X ∈ T) : R.daggerLie X ∈ T := P.dagger_mem_leviLie hx
  have ht (X : R.lieAlgebra) (hx : X ∈ T) : R.lieCartan X ∈ T := (T).neg_mem (hd X hx)
  constructor
  · obtain ⟨C,hC,hTC⟩ := R.exists_cartan_of_abelian_of_dagger_stable (h := T)
      (fun X hX Y hY => Subtype.ext (sub_eq_zero.mpr (P.commute_abelianLeviLie hc hX hY))) hd
    have hCT : C ≤ T := by
      intro X hX
      refine P.mem_leviLie.mpr ⟨X.property, fun H hH => ?_⟩
      let Y : R.lieAlgebra := ⟨H, P.splitPart_le hH⟩
      have hy : Y ∈ C := hTC (show Y ∈ T from P.splitPart_le_leviLie hH)
      exact R.commute_of_mem_cartan hC hX hy
    exact (le_antisymm hCT hTC : C = T) ▸ hC
  · refine le_antisymm (by rintro _ ⟨x,hx,rfl⟩; exact ht x hx) ?_
    intro X hx
    refine ⟨_, ht X hx, Subtype.ext ?_⟩
    simp only [R.coe_lieCartan, map_neg, R.dagger.apply_apply, neg_neg]

include hc in
theorem split_abelianLevi :
    P.splitPart = ((T).toSubmodule ⊓ R.pSpace).map R.lieAlgebra.toSubmodule.subtype := by
  refine le_antisymm (fun X hX => ⟨⟨X, P.splitPart_le hX⟩,
    ⟨P.splitPart_le_leviLie hX, R.mem_pSpace.mpr (P.dagger_eq _ hX)⟩, rfl⟩) ?_
  rintro _ ⟨X, ⟨hx,hp⟩, rfl⟩
  exact P.mem_splitPart _ X.property (R.mem_pSpace.mp hp) fun Y hy he =>
    P.commute_abelianLeviLie hc hx (P.mem_leviLie.mpr ⟨hy,fun H hH => (he H hH).symm⟩)

include hc in
theorem mem_cartanSubgroup_abelianLevi (x : R.zeroGroup) (hx : (x : G) ∈ L) :
    x ∈ R.cartanSubgroup T := by
  intro X hX
  let Y : P.leviGroup.lieAlgebra := ⟨X, P.mem_leviGroup_lieAlgebra.mpr hX⟩
  apply (R.adjoint_eq_self_iff_commute _ X).mpr
  exact (P.leviGroup.adjoint_eq_self_iff_commute ⟨x,hx⟩ Y).mp (P.adjoint_abelianLevi hc _ _)

/-- Equality of two nonempty finite sums of multiplicative characters implies a match,
including when the terms have repetitions. -/
theorem exists_matching_character {H I : Type*} [Group H] (s : Finset I) (hs : s.Nonempty)
    (f g : I → H →* ℂ) (he : ∀ x, ∑ i ∈ s, f i x = ∑ i ∈ s, g i x) :
    ∃ i j, f i = g j := by
  classical
  let span := Finsupp.linearCombination ℂ (fun χ : H →* ℂ => (χ : H → ℂ))
  have hspan : span (∑ i ∈ s, Finsupp.single (f i) (1 : ℂ)) =
      span (∑ i ∈ s, Finsupp.single (g i) (1 : ℂ)) := by
    funext x
    simpa only [span, map_sum, Finsupp.linearCombination_single, one_smul, Finset.sum_apply]
      using he x
  obtain ⟨a,ha⟩ := hs
  have hc' := DFunLike.congr_fun
    ((linearIndependent_monoidHom H ℂ).finsuppLinearCombination_injective hspan) (f a)
  by_contra! hn
  have ha' : (s.filter (fun i => f i = f a)).Nonempty := ⟨a, Finset.mem_filter.mpr ⟨ha,rfl⟩⟩
  simp only [Finsupp.finsetSum_apply, Finsupp.single_apply,
    show ∀ j, g j ≠ f a from fun j => (hn a j).symm, ↓reduceIte, Finset.sum_const_zero,
    ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hc'
  exact (Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ha').ne' :
    ((s.filter fun i => f i = f a).card : ℂ) ≠ 0) hc'

end Langlands.RealReductive.ParabolicPair
