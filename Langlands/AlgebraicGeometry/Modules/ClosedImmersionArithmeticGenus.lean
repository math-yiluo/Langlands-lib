import Langlands.AlgebraicGeometry.Picard.RelativeEffectiveDivisorBaseChangeProof
import WeilConjectures.AlgebraicGeometry.Cohomology.Affine.AffineMorphism
import WeilConjectures.AlgebraicGeometry.Cohomology.DirectImage.AffineMorphism
import WeilConjectures.AlgebraicGeometry.Cohomology.DualityPairing
import WeilConjectures.AlgebraicGeometry.Cohomology.EulerChar

/-! # Arithmetic genus under closed immersion in dimension at most one -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.Picard.StructureKernelModule

noncomputable section

namespace Langlands.AlgebraicGeometry.Modules

/-- The arithmetic genus of a closed subscheme of a proper scheme of dimension at most
one is at most that of the ambient scheme. -/
theorem arithmeticGenus_le_of_isClosedImmersion {k : Type u} [Field k]
    {X Y : Scheme.{u}} (p : X ⟶ Spec (.of k)) [IsProper p] (i : Y ⟶ X)
    [IsClosedImmersion i] (hdim : topologicalKrullDim X ≤ 1) :
    letI : X.Over (Spec (.of k)) := ⟨p⟩
    letI : Y.Over (Spec (.of k)) := ⟨i ≫ p⟩
    Scheme.arithmeticGenus k Y ≤ Scheme.arithmeticGenus k X := by
  letI : X.Over (Spec (.of k)) := ⟨p⟩
  letI : Y.Over (Spec (.of k)) := ⟨i ≫ p⟩
  haveI : i.IsOver (Spec (.of k)) := ⟨rfl⟩
  haveI : IsProper (X ↘ Spec (.of k)) := ‹IsProper p›
  haveI : IsNoetherian X := isNoetherian_of_locallyOfFiniteType p
  let S := ShortComplex.mk (kernelModuleι i) (unitToPushforwardUnit i) (kernelModule_condition i)
  have hS : S.ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel S (kernelModuleIsKernel i)
      mono_f := mono_of_isLimit_fork (kernelModuleIsKernel i)
      epi_g := Langlands.AlgebraicGeometry.Picard.RelativeEffectiveDivisorBaseChangeProof.epi_unitToPushforwardUnit i }
  have h₂ : topologicalKrullDim X < (2 : WithBot ℕ∞) := hdim.trans_lt (by decide)
  haveI : Subsingleton (S.X₁.H (1 + 1)) :=
    Scheme.Modules.subsingleton_H_of_topologicalKrullDim_lt _ h₂
  haveI : (SheafOfModules.unit X.ringCatSheaf).IsInvertible :=
    SheafOfModules.instIsInvertibleUnit.{u, u, u}
  haveI : (SheafOfModules.unit X.ringCatSheaf).IsFiniteLocallyFree :=
    SheafOfModules.IsInvertible.isFiniteLocallyFree.{u, u, u} _
  haveI : (SheafOfModules.unit X.ringCatSheaf).IsFinitePresentation :=
    SheafOfModules.IsFiniteLocallyFree.isFinitePresentation.{u, u, u} _
  haveI : FiniteDimensional k (S.X₂.H 1) := Scheme.Modules.finiteDimensional_H_of_isProper (k := k)
    (SheafOfModules.unit X.ringCatSheaf) 1
  have hmap : Function.Surjective (Scheme.Modules.H.mapLinearMap k S.g 1) :=
    Scheme.Modules.H.surjective_map_g hS 1
  have hfin := LinearMap.finrank_le_finrank_of_surjective hmap
  haveI := SheafOfModules.isQuasicoherent_unit (R := Y.ringCatSheaf)
  calc
    Scheme.arithmeticGenus k Y = S.X₃.finrankH k 1 :=
      (Scheme.Modules.finrankH_pushforward_of_isAffineHom k i (SheafOfModules.unit Y.ringCatSheaf) 1).symm
    _ ≤ Scheme.arithmeticGenus k X := hfin

end Langlands.AlgebraicGeometry.Modules
