import Langlands.Correspondence.Laumon.NativeCondensedWeilTensorCanonical
import WeilConjectures.WeilSheaf.Native.NativeCondensedRealizationSheafTensor
import WeilConjectures.WeilSheaf.CondensedModelWeilDerived

/-! # Tensor compatibility of geometric descent on sheaves -/

noncomputable section
universe u
open CategoryTheory MonoidalCategory Endofunctor AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace Langlands.Geometry.Perverse.WeightAmplification

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private def pairTensor {C : Type*} [Category* C] [MonoidalCategory C]
    (P : C ⥤ C) [P.Monoidal] : IsoAlgebra P × IsoAlgebra P ⥤ IsoAlgebra P where
  obj A := (IsoAlgebra.tensorWith P A.2.str).obj A.1
  map {A B} f := ObjectProperty.homMk {
    f := f.1.hom.f ⊗ₘ f.2.hom.f
    h := by
      change P.map (f.1.hom.f ⊗ₘ f.2.hom.f) ≫
          (Functor.OplaxMonoidal.δ P B.1.carrier B.2.carrier ≫ (B.1.str.hom ⊗ₘ B.2.str.hom)) =
        (Functor.OplaxMonoidal.δ P A.1.carrier A.2.carrier ≫ (A.1.str.hom ⊗ₘ A.2.str.hom)) ≫
          (f.1.hom.f ⊗ₘ f.2.hom.f)
      have h₁ : P.map f.1.hom.f ≫ B.1.str.hom = A.1.str.hom ≫ f.1.hom.f := f.1.hom.h
      have h₂ : P.map f.2.hom.f ≫ B.2.str.hom = A.2.str.hom ≫ f.2.hom.f := f.2.hom.h
      rw [← Category.assoc, ← Functor.OplaxMonoidal.δ_natural, Category.assoc,
        tensorHom_comp_tensorHom, h₁, h₂, Category.assoc, tensorHom_comp_tensorHom] }
  map_id A := by
    apply IsoAlgebra.hom_ext
    exact id_tensorHom_id _ _
  map_comp f g := by
    apply IsoAlgebra.hom_ext
    exact (tensorHom_comp_tensorHom _ _ _ _).symm

section

variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] {P : C ⥤ D} {Q : D ⥤ D}

private def liftInvariantIso (s : P ⋙ Q ≅ P) : C ⥤ IsoAlgebra Q where
  obj M := IsoAlgebra.mk _ (s.app M)
  map a := ObjectProperty.homMk { f := P.map a, h := s.hom.naturality a }

-- Bifunctorial version of the comparison in GeometricFiberWeilTensor.
private def tensorInvariant [P.Monoidal] [Q.Monoidal]
    (s : P ⋙ Q ≅ P) [s.hom.IsMonoidal] :
    Functor.uncurry.obj (curriedTensor C) ⋙ liftInvariantIso s ≅
      (liftInvariantIso s).prod (liftInvariantIso s) ⋙ pairTensor Q := by
  refine NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _
    (Algebra.isoMk (Functor.Monoidal.μIso P A.1 A.2).symm ?_)) ?_
  · obtain ⟨M, L⟩ := A
    change Q.map (Functor.OplaxMonoidal.δ P M L) ≫
      (Functor.OplaxMonoidal.δ Q (P.obj M) (P.obj L) ≫ (s.hom.app M ⊗ₘ s.hom.app L)) =
        s.hom.app (M ⊗ L) ≫ Functor.OplaxMonoidal.δ P M L
    apply (cancel_epi (Functor.LaxMonoidal.μ Q (P.obj M) (P.obj L) ≫
      Q.map (Functor.LaxMonoidal.μ P M L))).mp
    have hs := NatTrans.IsMonoidal.tensor (τ := s.hom) M L
    simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_obj] at hs
    rw [Category.assoc, ← Q.map_comp_assoc, Functor.Monoidal.μ_δ, Q.map_id, Category.id_comp,
      Functor.Monoidal.μ_δ_assoc, ← Category.assoc, hs, Category.assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]
  · intro A B f
    apply IsoAlgebra.hom_ext
    have h := Functor.OplaxMonoidal.δ_natural P f.1 f.2
    rw [MonoidalCategory.tensorHom_def f.1 f.2] at h
    exact h.symm

end

open ProEtale ProEtale.CondensedRing ProEtaleWeilSheaf
attribute [local instance] CondensedRing.monoidal_upperStar

section
variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

set_option maxHeartbeats 130000 in
private def fibreTensor :
    letI := geometricGaloisFrobeniusLowerStarMonoidal Λ f
    Functor.uncurry.obj (curriedTensor _) ⋙ geometricFiberWeilLowerStar Λ f ≅
      (geometricFiberWeilLowerStar Λ f).prod (geometricFiberWeilLowerStar Λ f) ⋙
        pairTensor (CondensedRing.lowerStar Λ f.geometricGaloisFrobenius.asIso.inv) := by
  letI := geometricGaloisFrobeniusLowerStarMonoidal Λ f
  let P := CondensedRing.upperStar Λ f.geometricFiberProj
  letI : P.Monoidal := monoidal_upperStar Λ _
  haveI := geometricFiberProjLowerStarFrobeniusIso_isMonoidal Λ f
  exact tensorInvariant (geometricFiberProjLowerStarFrobeniusIso Λ f)

end

attribute [local instance 5000] ProEtale.sheafMonoidalCategory ProEtale.sheafBraidedCategory
attribute [local instance 5000] CondensedRing.monoidal_upperStar

variable (k : Type u) [Field k] [Finite k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Scheme.{u}) [X.Over (Spec (.of k))]
local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "π" => (X ↘ Spec (CommRingCat.of k))
local notation "Q" => CondensedRing.lowerStar Λ (Iso.inv (Aut.asIso (Scheme.Hom.geometricGaloisFrobenius π)))
local notation "D" => geometricFiberWeilLowerStar Λ π
local notation "E" => condensedEquivalence k ℓ X
local notation "R" => (D) ⋙ Equivalence.inverse E

private def coefficientTensor :
    letI := geometricGaloisFrobeniusLowerStarMonoidal Λ π
    (E).functor.prod (E).functor ⋙ pairTensor Q ≅ nativeOpenSheafTensor k ℓ X ⋙ (E).functor := by
  letI := geometricGaloisFrobeniusLowerStarMonoidal Λ π
  refine NatIso.ofComponents (fun A ↦ ((tensorFunctorCompToCondensedIso k ℓ X A.2).app A.1).symm) ?_
  intro A B f
  apply IsoAlgebra.hom_ext
  have h := (condensedRealizationSheafTensorIso k ℓ X).inv.naturality f
  rw [condensedRealizationSheafTensorIso_inv_app, condensedRealizationSheafTensorIso_inv_app] at h
  change (_ ⊗ₘ _) ≫ _ = _ ≫ _
  rw [MonoidalCategory.tensorHom_def]
  exact h

def sheafDescentTensor :
    Functor.uncurry.obj (curriedTensor _) ⋙ R ≅ (R).prod R ⋙ nativeOpenSheafTensor k ℓ X := by
  letI := geometricGaloisFrobeniusLowerStarMonoidal Λ π
  let a : (R) ⋙ (E).functor ≅ D := Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft D (E).counitIso ≪≫ Functor.rightUnitor _
  exact ((E).fullyFaithfulFunctor.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (Functor.uncurry.obj (curriedTensor _)) a ≪≫
      fibreTensor Λ π ≪≫ Functor.isoWhiskerRight (NatIso.prod a.symm a.symm) (pairTensor Q) ≪≫
      Functor.isoWhiskerLeft ((R).prod R) (coefficientTensor k ℓ X))

end Langlands.Geometry.Perverse.WeightAmplification
