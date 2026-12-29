import Langlands.Endoscopy.Global.AuxiliaryFibreProduct
import Langlands.Endoscopy.Global.QuasiSplitAuxiliary
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Global K-families realizing a prescribed auxiliary z-extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.Global Langlands.GroupScheme Langlands.Stabilization.Geometric

set_option autoImplicit false

namespace Langlands.Endoscopy.Global

variable {F : Type} [Field F] [NumberField F]

open Langlands.LocalGalois.Separable GroupScheme.GaloisPointComparison in
/-- Both quasi-splitness and the split maximal torus over the maximal unramified
field transport along an isomorphism of the groups at the place. -/
theorem IsUnramifiedGroup.of_iso {v : FinitePlace F}
    {G H : GroupScheme (Spec (CommRingCat.of (AtPlace F (.inr v))))}
    (e : G ≅ H) (h : IsUnramifiedGroup v H) : IsUnramifiedGroup v G := by
  let : ValuativeRel (AtPlace F (.inr v)) := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField (AtPlace F (.inr v)) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  obtain ⟨hq, T, i, ht, hi⟩ := h
  let b := baseMap (AtPlace F (.inr v)) (inertiaFixedField (AtPlace F (.inr v)))
  exact ⟨IsQuasiSplit.of_iso e hq, T, _, ht, hi.comp_iso ((GroupScheme.baseChange b).mapIso e.symm)⟩

/-- Unramifiedness of the base change of a global group to a finite completion. -/
abbrev UnramifiedAt (v : FinitePlace F) (G : GroupScheme (Spec (CommRingCat.of F))) : Prop :=
  IsUnramifiedGroup v ((GroupScheme.baseChange (algebraBaseMap F (AtPlace F (.inr v)))).obj G)

namespace Realization

variable {S : Setting F} {D : S.Datum} (R : Realization D)

/-- Geometric data of an auxiliary extension. The component of the quotient
is indexed by the image of the designated index upstairs. -/
structure AuxiliaryFamily where
  base : GlobalKGroup F
  H : GlobalKGroup F
  extension : GlobalCentralExtension H base
  index : H.Index
  baseIso : (base.component (extension.index index)).G ≅ R.group.G
  simplyConnected : ∀ i, IsIso (H.component i).π
  baseClosure : ∀ v, (base.localization v).closure = (S.G.localization v).closure
  closure : ∀ v, (H.localization v).closure = (S.G.localization v).closure

namespace AuxiliaryFamily

variable {R} (A : R.AuxiliaryFamily)

/-- The extension seen on the designated component, over the given realization. -/
def z : ZExtension R.group.G :=
  AuxiliaryFibreProduct.componentExtension A.extension A.index (Iso.refl _ ≪≫ A.baseIso) R.group.reductive
    (A.simplyConnected A.index)

/-- The four geometric conditions of `QuasiSplitAuxiliary.IsUnramifiedAt`. -/
def IsGoodAt (v : FinitePlace F) : Prop :=
  let j := (A.H.localization (.inr v)).index A.index
  let G := ((A.H.localGroup (.inr v)).component j).G
  let q := A.extension.localExtension (.inr v)
  IsUnramifiedGroup v G ∧
  IsUnramifiedGroup v (A.extension.globalKernel.localTorus (.inr v)).Z.toGrp ∧
  (letI := FiniteCompletion.valuativeRel v
    ∃ M : IntegralModel 𝒪[FiniteCompletion F v] (FiniteCompletion F v) G,
      IsReductive M.group ∧ M.integralPoints = A.H.integral v j) ∧
  (A.H.integral v j).map (rationalPoints.map (q.map j)) = A.base.integral v (q.index j)

/-- Realize a given quasi-split z-extension in full global K-families, choosing
hyperspecial subgroups at every finite place where source and kernel are unramified. -/
def ExistenceStatement {F : Type} [Field F] [NumberField F] : Prop :=
  ∀ (S : Setting F) (D : S.Datum) (R : Realization D) (z : ZExtension R.group.G),
    IsQuasiSplit z.H → ∃ A : R.AuxiliaryFamily, A.z = z ∧
      ∀ v : FinitePlace F, UnramifiedAt v z.H → UnramifiedAt v z.Z.toGrp → A.IsGoodAt v

end AuxiliaryFamily
end Realization
end Langlands.Endoscopy.Global
