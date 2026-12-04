import Langlands.Correspondence.Laumon.SectionCoincidenceClass
import WeilConjectures.SmoothPurity.TraceBaseChange

/-!
# Adjoints of coincidence classes

The adjoint of a coincidence class is the ordinary pullback of the adjoint of the section
class, using compact-support base change to identify its source.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {S X D : Over (Spec (.of k))}
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType D.hom] [QuasiCompact D.hom] [IsSeparated D.hom]
  {σ τ : S ⟶ X} {i₁ i₂ : D ⟶ S}

/-- The exchange used in the definition of the coincidence class is exceptional base change. -/
theorem coincidenceRestriction_eq_upperShriekBaseChange (sq : IsPullback i₁ i₂ σ τ)
    (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    coincidenceRestriction sq M = upperShriekBaseChange ℓ sq M := by
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  apply ((boundedConstructibleUpperShriekAdjunction ℓ i₂).homEquiv _ _).symm.injective
  rw [upperShriekBaseChange, Equiv.symm_apply_apply]
  rw [← NatIso.isIso_inv_app (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)]
  unfold coincidenceRestriction coincidenceUpperShriekLowerStarIso
  exact Adjunction.homEquiv_symm_homEquiv_symm_map_unit_comp_conjugateIsoEquiv
    (boundedConstructibleUpperShriekAdjunction ℓ σ)
    (boundedConstructibleUpperStarLowerStarAdjunction ℓ τ)
    (boundedConstructibleUpperStarLowerStarAdjunction ℓ i₁)
    (boundedConstructibleUpperShriekAdjunction ℓ i₂)
    (coincidenceLowerShriekBaseChangeIso sq) M

/-- Adjunction for `Ri₂_! ⊣ Ri₂^!` presents the coincidence class as the pullback along `τ`
of the adjoint of the section class, with compact-support base change at the unit. -/
theorem homEquiv_symm_coincidenceClass (p : X ⟶ S) (hσ : σ ≫ p = 𝟙 S)
    (sq : IsPullback i₁ i₂ σ τ) :
    ((boundedConstructibleUpperShriekAdjunction ℓ i₂).homEquiv _ _).symm
        (coincidenceClass p hσ sq) =
      (boundedConstructibleLowerShriek ℓ i₂).map
          (Functor.Monoidal.εIso (boundedConstructibleUpperStar _ ℓ i₁)).hom ≫
        (coincidenceLowerShriekBaseChangeIso sq).inv.app (𝟙_ _) ≫
        (boundedConstructibleUpperStar _ ℓ τ).map
          (((boundedConstructibleUpperShriekAdjunction ℓ σ).homEquiv _ _).symm
            (sectionClass ℓ p σ hσ)) := by
  have := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  rw [coincidenceClass, coincidenceRestriction_eq_upperShriekBaseChange,
    Adjunction.homEquiv_naturality_left_symm,
    homEquiv_symm_map_comp_upperShriekBaseChange, Adjunction.homEquiv_counit,
    ← NatIso.isIso_inv_app (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)]
  rfl

end Langlands.Henniart.Laumon
