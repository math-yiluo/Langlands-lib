import Langlands.Correspondence.Laumon.SupportedClassClopenRestriction
import Langlands.Correspondence.Laumon.SupportedClassProperPushforward

/-!
# Integrating the supported class on an open component

A multiple computed in the supported class of an open component gives the
same multiple for its local term. The coefficient is composed before
integration and the restriction and proper pushforward formulas identify
the class on the component.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {B F S : Over (Spec (.of k))}
  [QuasiCompact B.hom] [IsProper B.hom]
  [LocallyOfFiniteType F.hom] [QuasiCompact F.hom] [IsSeparated F.hom]
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "D[" W "]" => Dᵇc(Over.left W)⟦Λ⟧
local notation "R[" f "]" => boundedConstructibleLowerShriek ℓ f
local notation "J[" f "]" => boundedConstructibleUpperShriekAdjunction ℓ f
local notation "unit(" W ")" => (𝟙_ D[W])

set_option backward.isDefEq.respectTransparency false in
private theorem borelMooreOfSupportedTranspose_map_nsmul (f : RationalPoint S)
    (ξ : R[f].obj unit(point k) ⟶ dualizingComplex' ℓ S) (m : ℕ) :
    borelMooreOfSupportedTranspose ℓ f (m • ξ) = m • borelMooreOfSupportedTranspose ℓ f ξ := by
  let e := J[f].homAddEquiv (unit(point k)) (dualizingComplex' ℓ S)
  change e (m • ξ) ≫ (dualizingComplexComp ℓ f).hom =
    m • (e ξ ≫ (dualizingComplexComp ℓ f).hom)
  rw [map_nsmul, Preadditive.nsmul_comp]

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- A comparison on transposed classes gives the same comparison on the local term. -/
theorem localTerm_eq_nsmul_of_restrictSupportedClass
    (j : B ⟶ F) [IsOpenImmersion j.left] [IsClosedImmersion j.left]
    (f : F ⟶ S) (r : RationalPoint B) {x : RationalPoint S} (hx : r ≫ (j ≫ f) = x)
    {M : D[S]} (θ : M ⟶ dualizingComplex' ℓ S) (z : R[f].obj unit(F) ⟶ M)
    (ζ : R[x].obj unit(point k) ⟶ M) (m : ℕ)
    (h : restrictSupportedClass ℓ j f z = properSupportComparison ℓ r (j ≫ f) ≫
      (m • (eqToHom (congrArg (fun y : RationalPoint S ↦ R[y].obj unit(point k)) hx) ≫ ζ))) :
    (borelMooreOfSupportedTranspose ℓ f (z ≫ θ)).localTerm j =
      m • (borelMooreOfSupportedTranspose ℓ x (ζ ≫ θ)).integral := by
  subst x
  simp only [eqToHom_refl, Category.id_comp] at h
  have hB : restrictSupportedClass ℓ j f (z ≫ θ) =
      properSupportComparison ℓ r (j ≫ f) ≫ (m • (ζ ≫ θ)) := by
    rw [show restrictSupportedClass ℓ j f (z ≫ θ) = restrictSupportedClass ℓ j f z ≫ θ by
      simp only [restrictSupportedClass, Category.assoc], h, Category.assoc, Preadditive.nsmul_comp]
  rw [BorelMooreSection.localTerm]
  rw [show (borelMooreOfSupportedTranspose ℓ f (z ≫ θ)).restrict j =
      borelMooreOfSupportedTranspose ℓ (j ≫ f) (restrictSupportedClass ℓ j f (z ≫ θ)) from
      (restrictSupportedClass_borelMoore ℓ (j := j) (f := f) (z ≫ θ)).symm,
    hB, borelMooreOfSupportedTranspose_pushforward, BorelMooreSection.integral_pushforward,
    borelMooreOfSupportedTranspose_map_nsmul]
  exact map_nsmul (BorelMooreSection.integralAddMonoidHom ℓ (point k)) _ _

end Langlands.Henniart.Laumon
