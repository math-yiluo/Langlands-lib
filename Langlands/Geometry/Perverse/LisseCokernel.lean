import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor
import WeilConjectures.ConstructibleSheaf.ProEtaleModule.IsoClosed

/-! # Local finite presentation of cokernels of locally free sheaves -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Obj
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

variable {X : Scheme.{u}}
variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

omit [IsCommMonObj Λ] in
private theorem presentedCokernel
    {M N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (ProEtale.condensedRingObj Λ X)}
    (f : M ⟶ N)
    (hM : Mod.IsFree (ProEtale.condensedRingObj Λ X) M)
    (hN : Mod.IsFree (ProEtale.condensedRingObj Λ X) N) :
    Mod.IsFinitelyPresented (ProEtale.condensedRingObj Λ X) (cokernel f) := by
  obtain ⟨m, ⟨i⟩⟩ := hM
  obtain ⟨n, ⟨j⟩⟩ := hN
  let g := i.inv ≫ f ≫ j.hom
  exact ⟨n, m, g, ⟨cokernel.mapIso f g i j (by simp [g])⟩⟩

set_option maxHeartbeats 1000000 in
private theorem presentedCokernelOfFreeSource
    {M N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (ProEtale.condensedRingObj Λ X)}
    (f : M ⟶ N)
    (hM : Mod.IsFree (ProEtale.condensedRingObj Λ X) M)
    (hN : ProEtale.IsLocallyFree (ProEtale.condensedRingObj Λ X) N) :
    ProEtale.IsLocallyFinitelyPresented (ProEtale.condensedRingObj Λ X) (cokernel f) := by
  obtain ⟨𝒱, h𝒱⟩ := (ProEtale.isLocallyFree_iff N).mp hN
  refine (ProEtale.isLocallyFinitelyPresented_iff (cokernel f)).mpr ⟨𝒱, fun j ↦ ?_⟩
  let G := upperStar Λ (𝒱.f j)
  exact (presentedCokernel Λ (G.map f) (IsFree.upperStar Λ (𝒱.f j) hM) (h𝒱 j)).of_iso
    (PreservesCokernel.iso G f).symm

set_option maxHeartbeats 1000000 in
theorem locallyPresentedCokernel
    {M N : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (ProEtale.condensedRingObj Λ X)}
    (f : M ⟶ N)
    (hM : ProEtale.IsLocallyFree (ProEtale.condensedRingObj Λ X) M)
    (hN : ProEtale.IsLocallyFree (ProEtale.condensedRingObj Λ X) N) :
    ProEtale.IsLocallyFinitelyPresented (ProEtale.condensedRingObj Λ X) (cokernel f) := by
  obtain ⟨𝒰, h𝒰⟩ := (ProEtale.isLocallyFree_iff M).mp hM
  refine ProEtale.isLocallyFinitelyPresented_of_cover (M := cokernel f) 𝒰 fun i ↦ ?_
  let G := upperStar Λ (𝒰.f i)
  exact (presentedCokernelOfFreeSource Λ (G.map f) (h𝒰 i) (hN.upperStar Λ (𝒰.f i))).of_iso
    (PreservesCokernel.iso G f).symm

end Langlands.Geometry.Perverse
