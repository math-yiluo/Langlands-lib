import Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.FieldPoints
import Langlands.Shimura.Coefficients.Etale
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! # Fixed points under a torsor refinement of a correspondence -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped BigOperators

namespace Langlands.Geometry.EtaleCorrespondenceRefinement

open Langlands.Shimura.Coefficients

variable {T X C C' : Scheme.{u}} (s : X ⟶ T) (c₁ c₂ : C ⟶ X) (F : X ⟶ X)

/-- The points of the correspondence over `T` at which the first leg agrees with the second
followed by `F`. -/
abbrev AgreementPoints :=
  {y : T ⟶ C // y ≫ c₁ ≫ s = 𝟙 _ ∧ y ≫ c₁ = (y ≫ c₂) ≫ F}

/-- A point of the refined correspondence induces a point of the original correspondence. -/
def projectAgreementPoint (π : C' ⟶ C) :
    AgreementPoints s (π ≫ c₁) (π ≫ c₂) F → AgreementPoints s c₁ c₂ F :=
  fun z => ⟨z.1 ≫ π, by simpa only [Category.assoc] using z.2⟩

/-- Refining both legs by `π` makes the agreement points the disjoint union of all lifts
of the original agreement points. -/
def agreementPointsEquiv (π : C' ⟶ C) :
    AgreementPoints s (π ≫ c₁) (π ≫ c₂) F ≃
      Σ y : AgreementPoints s c₁ c₂ F, {z : T ⟶ C' // z ≫ π = y.1} where
  toFun z := ⟨projectAgreementPoint s c₁ c₂ F π z, ⟨z.1, rfl⟩⟩
  invFun yz := ⟨yz.2.1, by
    have h := yz.1.2
    rw [← yz.2.2] at h
    simpa only [Category.assoc] using h⟩
  left_inv _ := Subtype.ext rfl
  right_inv := by
    rintro ⟨⟨y, hy⟩, ⟨z, hz⟩⟩
    change z ≫ π = y at hz
    subst y
    rfl

section Torsor

variable {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
  {Γ : Type u} [Group Γ] (P : Action C.Etale Γ) (hP : IsFiniteGeometricTorsor C P)

/-- A chosen lift in the geometric fibre of a finite torsor identifies that fibre with the deck
group by its free transitive action. -/
def torsorFibreEquiv (y : Spec (.of Ω) ⟶ C) :
    Γ ≃ {z : Spec (.of Ω) ⟶ P.V.left // z ≫ P.V.hom = y} := by
  letI : IsFinite P.V.hom := hP.2.1
  let ⟨z, hz⟩ := Classical.indefiniteDescription _
    (Langlands.AlgebraicGeometry.LangWeil.SpaceFamily.exists_lift_of_mem_range P.V.hom y
      (hP.2.2.1 _))
  let lift (g : Γ) : {z : Spec (.of Ω) ⟶ P.V.left // z ≫ P.V.hom = y} :=
    ⟨z ≫ (P.ρ g).asHom.left, by
      rw [Category.assoc, MorphismProperty.Over.w ((P.ρ g).asHom), hz]⟩
  refine Equiv.ofBijective lift ⟨?_, ?_⟩
  · intro g g' h
    obtain ⟨a, _, hu⟩ := hP.2.2.2 Ω z (lift g).1 (hz.trans (lift g).2.symm)
    exact (hu g rfl).trans (hu g' (congrArg Subtype.val h.symm)).symm
  · intro w
    obtain ⟨g, hg, _⟩ := hP.2.2.2 Ω z w.1 (hz.trans w.2.symm)
    exact ⟨g, Subtype.ext hg⟩

variable (sΩ : X ⟶ Spec (.of Ω))

/-- The agreement points of a torsor refinement are indexed by the original points and a deck
element above each point. The first coordinate is the projection along the refinement. -/
def torsorAgreementPointsEquiv :
    AgreementPoints sΩ (P.V.hom ≫ c₁) (P.V.hom ≫ c₂) F ≃
      AgreementPoints sΩ c₁ c₂ F × Γ :=
  (agreementPointsEquiv sΩ c₁ c₂ F P.V.hom).trans
    (Equiv.sigmaEquivProdOfEquiv fun y => (torsorFibreEquiv P hP y.1).symm)

include hP in
/-- The sum of weights pulled back from the agreement points of the original correspondence
is multiplied by the number of deck elements of the refinement. -/
theorem sum_torsorAgreementPoints [Fintype Γ] {M : Type*} [AddCommMonoid M]
    [Finite (AgreementPoints sΩ (P.V.hom ≫ c₁) (P.V.hom ≫ c₂) F)]
    (w : AgreementPoints sΩ c₁ c₂ F → M) :
    (∑ᶠ z, w (projectAgreementPoint sΩ c₁ c₂ F P.V.hom z)) = Fintype.card Γ • ∑ᶠ y, w y := by
  classical
  let e := torsorAgreementPointsEquiv c₁ c₂ F P hP sΩ
  have : Finite (AgreementPoints sΩ c₁ c₂ F) := Finite.of_injective
    (fun y => e.symm (y, 1)) (fun _ _ h => congrArg Prod.fst (e.symm.injective h))
  let := Fintype.ofFinite (AgreementPoints sΩ c₁ c₂ F)
  let := Fintype.ofFinite (AgreementPoints sΩ (P.V.hom ≫ c₁) (P.V.hom ≫ c₂) F)
  simp only [finsum_eq_sum_of_fintype]
  calc
    _ = ∑ yz : AgreementPoints sΩ c₁ c₂ F × Γ, w yz.1 :=
      Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by simp [Fintype.sum_prod_type, ← Finset.smul_sum]

end Torsor

end Langlands.Geometry.EtaleCorrespondenceRefinement
