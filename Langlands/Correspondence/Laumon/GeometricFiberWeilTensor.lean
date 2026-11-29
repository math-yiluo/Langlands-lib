import Langlands.MathlibBase
import WeilConjectures.WeilSheaf.CondensedModelWeilCoherence
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.CompMonoidal
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.UnitCoherence
import WeilConjectures.CategoryTheory.Endofunctor.StrictPairTensor
import WeilConjectures.Mathlib.CategoryTheory.Monoidal.NaturalTransformationOplax

/-!
# Tensor and descent to the geometric fibre

The invariance isomorphism of the pullback to the geometric fibre is monoidal.
It identifies the tensor of descended sheaves with descent of their tensor.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Endofunctor
open scoped CategoryTheory.Obj

section Invariance

variable {C D : Type*} [Category* C] [Category* D]
  [MonoidalCategory C] [MonoidalCategory D] {P : C ⥤ D} {Q : D ⥤ D}

private def liftInvariantIso (s : P ⋙ Q ≅ P) : C ⥤ IsoAlgebra Q where
  obj M := IsoAlgebra.mk _ (s.app M)
  map a := ObjectProperty.homMk { f := P.map a, h := s.hom.naturality a }

private def tensorRightCompInvariantIso [P.Monoidal] [Q.Monoidal]
    (s : P ⋙ Q ≅ P) [s.hom.IsMonoidal] (L : C) :
    tensorRight L ⋙ liftInvariantIso s ≅
      liftInvariantIso s ⋙ IsoAlgebra.tensorWith Q ((liftInvariantIso s).obj L).str := by
  refine NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _
    (Algebra.isoMk (Functor.Monoidal.μIso P M L).symm ?_)) ?_
  · change Q.map (Functor.OplaxMonoidal.δ P M L) ≫
      (Functor.OplaxMonoidal.δ Q (P.obj M) (P.obj L) ≫ (s.hom.app M ⊗ₘ s.hom.app L)) =
        s.hom.app (M ⊗ L) ≫ Functor.OplaxMonoidal.δ P M L
    apply (cancel_epi (Functor.LaxMonoidal.μ Q (P.obj M) (P.obj L) ≫
      Q.map (Functor.LaxMonoidal.μ P M L))).mp
    have hs := NatTrans.IsMonoidal.tensor (τ := s.hom) M L
    simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_obj] at hs
    rw [Category.assoc, ← Q.map_comp_assoc, Functor.Monoidal.μ_δ, Q.map_id, Category.id_comp,
      Functor.Monoidal.μ_δ_assoc, ← Category.assoc, hs, Category.assoc, Functor.Monoidal.μ_δ,
      Category.comp_id]
  · intro M N a
    apply ObjectProperty.hom_ext
    apply Algebra.Hom.ext
    change P.map (a ▷ L) ≫ Functor.OplaxMonoidal.δ P N L =
      Functor.OplaxMonoidal.δ P M L ≫ (P.map a ⊗ₘ 𝟙 (P.obj L))
    simpa only [tensorHom_id] using (Functor.OplaxMonoidal.δ_natural_left P a L).symm

end Invariance

namespace AlgebraicGeometry.ProEtale.CondensedRing

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

attribute [local instance] monoidal_upperStar

local instance upperStarCompIsMonoidal {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    NatTrans.IsMonoidal (upperStarComp Λ f g).hom :=
  .of_η_δ _ (upperStarComp_hom_app_unit Λ f g)
    (fun M N ↦ (upperStarComp_hom_app_tensor_δ Λ f g M N).symm)

local instance upperStarCongrIsMonoidal {X Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    NatTrans.IsMonoidal (upperStarCongr Λ h).hom := by
  subst h
  rw [upperStarCongr_self]
  change NatTrans.IsMonoidal (𝟙 (upperStar Λ f))
  infer_instance

variable {k : Type u} [Field k] [Finite k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- A monoidal structure on the inverse Frobenius direct image, transported from the
Frobenius inverse image. -/
@[instance_reducible]
def geometricGaloisFrobeniusLowerStarMonoidal :
    (lowerStar Λ f.geometricGaloisFrobenius.asIso.inv).Monoidal :=
  Functor.Monoidal.transport (upperStarIsoLowerStarInv Λ f.geometricGaloisFrobenius.asIso)

/-- The invariance of geometric-fibre pullback under inverse Frobenius direct image respects
the unit and tensor comparisons. -/
theorem geometricFiberProjLowerStarFrobeniusIso_isMonoidal :
    letI := geometricGaloisFrobeniusLowerStarMonoidal Λ f
    NatTrans.IsMonoidal (geometricFiberProjLowerStarFrobeniusIso Λ f).hom := by
  let := geometricGaloisFrobeniusLowerStarMonoidal Λ f
  have := Functor.Monoidal.natTransIsMonoidal_of_transport
    (upperStarIsoLowerStarInv Λ f.geometricGaloisFrobenius.asIso)
  simp only [geometricFiberProjLowerStarFrobeniusIso, geometricFiberProjUpperStarFrobeniusIso,
    Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

/-- Tensoring with a fixed sheaf commutes with descent to condensed Weil sheaves. The
coefficient on the Weil side carries the induced Frobenius structure. -/
def tensorRightCompGeometricFiberWeilLowerStarIso
    (L : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)) :
    letI := geometricGaloisFrobeniusLowerStarMonoidal Λ f
    tensorRight L ⋙ geometricFiberWeilLowerStar Λ f ≅
      geometricFiberWeilLowerStar Λ f ⋙
        IsoAlgebra.tensorWith (lowerStar Λ f.geometricGaloisFrobenius.asIso.inv)
          ((geometricFiberWeilLowerStar Λ f).obj L).str := by
  letI := geometricGaloisFrobeniusLowerStarMonoidal Λ f
  let P := upperStar Λ f.geometricFiberProj
  letI : P.Monoidal := monoidal_upperStar Λ _
  haveI := geometricFiberProjLowerStarFrobeniusIso_isMonoidal Λ f
  exact tensorRightCompInvariantIso (geometricFiberProjLowerStarFrobeniusIso Λ f) L

end AlgebraicGeometry.ProEtale.CondensedRing
