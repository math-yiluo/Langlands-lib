import Langlands.Correspondence.Laumon.StationaryPhase

/-!
# A surviving stalk in the stationary phase decomposition

If the target nearby stalk is zero, every factor in the stationary phase
product is zero. If all factors except a chosen one vanish, restriction
to that factor is an isomorphism.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option quotPrecheck false

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

section Fan

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] {I : Type w} {F : I → C}
  {P : C} (p : ∀ i, P ⟶ F i) (h : IsLimit (Fan.mk P p)) (i : I)

private def fanFactorInclusion (j : I) : F i ⟶ F j := by
  classical
  exact if e : i = j then eqToHom (congrArg F e) else 0

private theorem fanFactorInclusion_self :
    fanFactorInclusion (F := F) i i = 𝟙 _ := by
  classical
  simp [fanFactorInclusion]

include p h in
private theorem fanFactor_isZero (hP : IsZero P) : IsZero (F i) := by
  let a := Fan.IsLimit.lift h (fanFactorInclusion (F := F) i)
  have ha : a ≫ p i = 𝟙 (F i) :=
    (Fan.IsLimit.fac h (fanFactorInclusion (F := F) i) i).trans (fanFactorInclusion_self i)
  apply (IsZero.iff_id_eq_zero _).2
  rw [← ha, hP.eq_of_src (p i) 0, comp_zero]

private def fanFactorIso (hz : ∀ j, j ≠ i → IsZero (F j)) : P ≅ F i where
  hom := p i
  inv := Fan.IsLimit.lift h (fanFactorInclusion (F := F) i)
  inv_hom_id :=
    (Fan.IsLimit.fac h (fanFactorInclusion (F := F) i) i).trans (fanFactorInclusion_self i)
  hom_inv_id := by
    apply Fan.IsLimit.hom_ext h
    intro j
    by_cases hj : j = i
    · subst j
      change (p i ≫ Fan.IsLimit.lift h (fanFactorInclusion (F := F) i)) ≫ p i = 𝟙 _ ≫ p i
      rw [Category.assoc, show Fan.IsLimit.lift h (fanFactorInclusion (F := F) i) ≫ p i = 𝟙 _ from
        (Fan.IsLimit.fac h (fanFactorInclusion (F := F) i) i).trans (fanFactorInclusion_self i),
        Category.comp_id, Category.id_comp]
    · exact (hz j hj).eq_of_tgt _ _

end Fan

section Fourier

variable {k : Type u} [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))
  (S : VanishingCyclesMaps (endStrictRingHom k)
    (fourierTraitProjection (infiniteFourierProjection k) (infiniteFourierTargetTrait k)))
  (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
  (hphase : IsInfiniteFourierStationaryPhase ℓ ψ S K)
  (U : (fourierLine k).left.Opens)
  (hU : ∀ n : ℤ, IsAdicLisseSheaf ((U.ι)^*ᵃ[ℓ].obj
    (curveCohomologySheaf ℓ (fourierLine k).left K n)))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "M" => L((finiteFourierTargetPoint k)^*⟦Λ⟧).obj (infiniteFourierTargetNearbyCycles ℓ ψ K)
local notation "C" => infiniteFourierChartVanishingCycles ℓ ψ K
local notation "P" => fun x : infiniteFourierSingularPoints k U ↦ L((x.1)^*⟦Λ⟧).obj C
local notation "p" => fun x : infiniteFourierSingularPoints k U ↦ infiniteFourierStalkRestriction ℓ ψ K x.1 x.2.1

include hphase hU in
/-- Every factor of the stationary phase product vanishes when the target nearby stalk does. -/
theorem isZero_infiniteFourierSingularStalk_of_isZero_targetNearbyStalk
    (hM : IsZero M) (x : infiniteFourierSingularPoints k U) :
    IsZero (P x) :=
  fanFactor_isZero p ((hphase.2.1 U hU).2.some) x hM

include hphase hU in
/-- The stationary phase restriction to a chosen point is invertible when
all other factors of the stationary phase product vanish. -/
def infiniteFourierStalkRestrictionIso_of_isZero_other (x : infiniteFourierSingularPoints k U)
    (hx : ∀ y, y ≠ x → IsZero (P y)) : M ≅ P x :=
  fanFactorIso p ((hphase.2.1 U hU).2.some) x hx

end Fourier

end Langlands.Henniart.Laumon
