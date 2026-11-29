import Langlands.MathlibBase
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import WeilConjectures.CategoryTheory.ModuleObjects.RegularEndSurjective
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseOverField
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LisseLatticeTransition
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LocallyFreeOfFinitelyPresentedField

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

namespace Langlands.Henniart.Laumon

private theorem splitMono_isIso_of_isFree
    {C : Type*} [Category* C] [MonoidalCategory C] [Abelian C] [MonoidalPreadditive C]
    [BraidedCategory C] {R : C} [MonObj R] [IsCommMonObj R]
    [PreservesFiniteColimits (tensorLeft R)] {M : Mod C R} (hM : Mod.IsFree R M)
    (f : M ⟶ M) [IsSplitMono f] : IsIso f := by
  obtain ⟨d, ⟨e⟩⟩ := hM
  let E := End (Mod.regular R)
  let : CommRing E :=
    { (inferInstance : Ring (End (Mod.regular R))) with
      mul_comm := fun a b ↦ by
        obtain ⟨a, rfl⟩ := Mod.regularEndRingHom_surjective (R := R) a
        obtain ⟨b, rfl⟩ := Mod.regularEndRingHom_surjective (R := R) b
        rw [← map_mul, ← map_mul, mul_comm a b] }
  let a := e.inv ≫ f ≫ e.hom
  let b := e.inv ≫ retraction f ≫ e.hom
  have h₁ : a ≫ b = 𝟙 _ := by
    simp only [a, b, Category.assoc, Iso.hom_inv_id_assoc, IsSplitMono.id_assoc, Iso.inv_hom_id]
  have h₂ : b ≫ a = 𝟙 _ := by
    apply Mod.finFreeMatrix_injective
    rw [Mod.finFreeMatrix_comp, Mod.finFreeMatrix_id, mul_eq_one_comm,
      ← Mod.finFreeMatrix_comp, h₁, Mod.finFreeMatrix_id]
  have : IsIso a := ⟨⟨b, h₁, h₂⟩⟩
  have hf : f = e.hom ≫ a ≫ e.inv := by simp [a]
  rw [hf]
  infer_instance

/-- A split monic endomorphism of a locally free coefficient module is invertible. -/
theorem splitMono_isIso_of_isLocallyFree
    {Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}} [MonObj Λ] [IsCommMonObj Λ]
    {X : Scheme.{u}} {M : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    (hM : IsLocallyFree (condensedRingObj Λ X) M) (f : M ⟶ M) [IsSplitMono f] :
    IsIso f := by
  obtain ⟨V, hV⟩ := (isLocallyFree_iff M).1 hM
  refine isIso_of_isIso_upperStar_map_of_cover Λ f V fun i ↦ ?_
  exact splitMono_isIso_of_isFree (hV i) ((CondensedRing.upperStar Λ (V.f i)).map f)

variable (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k]

local notation "R" => condensedRingObj (Profinite.padicAlgClRingObj ℓ) (Spec (CommRingCat.of k))
local notation "D" => ObjectProperty.FullSubcategory (boundedConstructible R)

private theorem splitMono_isIso_constructiblePoint (K : D) (f : K ⟶ K) [IsSplitMono f] :
    IsIso f := by
  let I := (boundedConstructible R).ι
  have h : IsIso (I.map f) := (DerivedCategory.isIso_iff _ (I.map f)).2 fun q ↦ by
    have hc := IsConstructibleModuleObject.isLocallyFinitelyPresented_of_isField (K.property.2 q)
    have hl := isLocallyFree_of_isLocallyFinitelyPresented_of_noetherianSpace ℓ (Spec (.of k)) hc
    exact splitMono_isIso_of_isLocallyFree hl ((DerivedCategory.homologyFunctor _ q).map (I.map f))
  exact isIso_of_fully_faithful I f

/-- A split monic endomorphism of a bounded constructible complex on the
spectrum of a field gives an automorphism. -/
def constructiblePointSplitMonoIso (K : D) (f : K ⟶ K) [IsSplitMono f] : K ≅ K :=
  @asIso _ _ _ _ _ (splitMono_isIso_constructiblePoint ℓ k K f)

end Langlands.Henniart.Laumon
