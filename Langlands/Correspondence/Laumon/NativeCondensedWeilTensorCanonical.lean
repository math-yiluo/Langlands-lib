import Langlands.Correspondence.Laumon.GeometricFiberWeilTensor
import Langlands.Correspondence.Laumon.CondensedDirectImageTensor
import Langlands.Correspondence.Laumon.NativeCondensedWeilTensor

/-! # Weil tensor and the transported Frobenius structure -/

noncomputable section

universe u

open CategoryTheory Endofunctor
open scoped CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtaleWeilSheaf

open ProEtale CondensedRing

attribute [local instance 4000] GrothendieckTopology.monoidalCategory_sheaf_of_essentiallySmall
  GrothendieckTopology.braidedCategory_sheaf_of_essentiallySmall
attribute [local instance 5000] ProEtale.sheafMonoidalCategory ProEtale.sheafBraidedCategory
attribute [local instance 5000] CondensedRing.monoidal_upperStar

private theorem tensorProjection_of_eq
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X Y : Scheme.{u}} (g : X ⟶ Y) {m n : (CondensedRing.lowerStar Λ g).Monoidal} (h : m = n)
    (hμ : @ModuleLowerStarTensorProjection Λ _ _ X Y g n.toLaxMonoidal) :
    @ModuleLowerStarTensorProjection Λ _ _ X Y g m.toLaxMonoidal :=
  h.symm ▸ hμ

private theorem tensorProjection_canonical
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X Y : Scheme.{u}} (e : X ≅ Y) :
    @ModuleLowerStarTensorProjection Λ _ _ X Y e.hom
      (moduleLowerStarStrongMonoidalOfIso Λ e).toLaxMonoidal :=
  tensorObjπ_moduleLowerStar_μ_hom Λ e.hom

private theorem tensorProjection_transport
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {X Y : Scheme.{u}} (e : X ≅ Y) :
    @ModuleLowerStarTensorProjection Λ _ _ Y X e.inv
      (Functor.Monoidal.transport (upperStarIsoLowerStarInv Λ e)).toLaxMonoidal :=
  tensorProjection_of_eq Λ e.inv (upperStarIsoLowerStarInv_transport_eq Λ e)
    (tensorProjection_canonical Λ e.symm)

variable (k : Type u) [Field k] [Finite k] (l : ℕ) [Fact l.Prime] [Fact (ringChar k ≠ l)]
  (X : Scheme.{u}) [X.Over (Spec (CommRingCat.of k))]

local notation "Λ" => Profinite.padicAlgClRingObj l

/-- The coefficient equivalence carries native Weil tensor to tensoring the condensed
Frobenius pairs using the transported monoidal structure of geometric-fibre descent. -/
def tensorFunctorCompToCondensedIso (L : ProEtaleWeilSheaf k l X) :
    let f := X ↘ Spec (CommRingCat.of k)
    letI : (CondensedRing.lowerStar Λ f.geometricGaloisFrobenius.asIso.inv).Monoidal :=
      geometricGaloisFrobeniusLowerStarMonoidal Λ f
    tensorFunctor k l X L ⋙ toCondensed k l X ≅
      toCondensed k l X ⋙ IsoAlgebra.tensorWith
        (CondensedRing.lowerStar Λ f.geometricGaloisFrobenius.asIso.inv)
        ((toCondensed k l X).obj L).str := by
  let f := X ↘ Spec (CommRingCat.of k)
  exact tensorFunctorCompToCondensedIsoOfTensorator k l X L
    (geometricGaloisFrobeniusLowerStarMonoidal Λ f)
    (tensorProjection_transport Λ f.geometricGaloisFrobenius.asIso)

end AlgebraicGeometry.ProEtaleWeilSheaf

#print axioms AlgebraicGeometry.ProEtaleWeilSheaf.tensorFunctorCompToCondensedIso
