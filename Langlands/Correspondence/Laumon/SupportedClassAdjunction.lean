import Langlands.Correspondence.Laumon.SupportedClassPullback
import WeilConjectures.SmoothPurity.TraceBaseChange

/-!
# Adjunction for supported pullback

Exceptional exchange is the adjoint of compact-support exchange. After
identifying the ordinary pullback of a unit with the unit, this gives the
adjunction formula for supported classes.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)]
  {X Y X' Y' : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  [LocallyOfFiniteType X'.hom] [QuasiCompact X'.hom] [IsSeparated X'.hom]
  [LocallyOfFiniteType Y'.hom] [QuasiCompact Y'.hom] [IsSeparated Y'.hom]
  {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X}

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "L[" g "]" => boundedConstructibleUpperStar Λ ℓ g
local notation "R[" g "]" => boundedConstructibleLowerShriek ℓ g
local notation "E[" g "]" => boundedConstructibleUpperShriek ℓ g
local notation "A[" g "]" => boundedConstructibleUpperShriekAdjunction ℓ g
local notation "unit(" Z ")" => (𝟙_ (Dᵇc(Over.left Z)⟦Λ⟧))
local notation "e" => Functor.Monoidal.εIso

set_option backward.isDefEq.respectTransparency false in
/-- The exceptional adjoint of a supported pullback is the ordinary pullback of
the exceptional adjoint followed by the exceptional base-change map. -/
theorem homEquiv_supportedClassPullback (sq : IsPullback g' f' f g)
    {M : Dᵇc(Y.left)⟦Λ⟧} (z : R[f].obj unit(X) ⟶ M) :
    (A[f'].homEquiv unit(X') (L[g].obj M)) (supportedClassPullback ℓ sq z) =
      (e L[g']).hom ≫ L[g'].map ((A[f].homEquiv unit(X) M) z) ≫
        upperShriekBaseChange ℓ sq M := by
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  let a := (A[f].homEquiv unit(X) M) z
  have ha : R[f].map a ≫ A[f].counit.app M = z :=
    (Adjunction.homEquiv_counit A[f] unit(X) M a).symm.trans
      ((A[f].homEquiv unit(X) M).symm_apply_apply z)
  apply (A[f'].homEquiv unit(X') (L[g].obj M)).symm.injective
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_naturality_left_symm]
  rw [homEquiv_symm_map_comp_upperShriekBaseChange, ha, supportedClassPullback_apply]
  rw [← cancel_epi (lowerShriekUnitBaseChangeIso ℓ sq).hom, Iso.hom_inv_id_assoc,
    lowerShriekUnitBaseChangeIso_hom, Category.assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    R[f'].map_id, Category.id_comp, IsIso.hom_inv_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- Pullback detects a supported class when the exceptional coefficient object is
the unit, exceptional exchange is invertible, and pullback detects endomorphisms
of the unit on the support. -/
theorem supportedClassPullback_injective (sq : IsPullback g' f' f g)
    {M : Dᵇc(Y.left)⟦Λ⟧} (a : unit(X) ≅ E[f].obj M)
    [IsIso (upperShriekBaseChange ℓ sq M)]
    (h : Function.Injective (fun t : unit(X) ⟶ unit(X) ↦ L[g'].map t)) :
    Function.Injective (supportedClassPullback ℓ sq (M := M)) := by
  intro z w hzw
  have hc := congrArg (A[f'].homEquiv unit(X') (L[g].obj M)) hzw
  simp only [homEquiv_supportedClassPullback, cancel_epi, cancel_mono] at hc
  apply (A[f].homEquiv unit(X) M).injective
  rw [← cancel_mono a.inv]
  apply h
  simp only [Functor.map_comp, hc]

end AlgebraicGeometry.ProEtale.CondensedRing

#print axioms AlgebraicGeometry.ProEtale.CondensedRing.homEquiv_supportedClassPullback
#print axioms AlgebraicGeometry.ProEtale.CondensedRing.supportedClassPullback_injective
