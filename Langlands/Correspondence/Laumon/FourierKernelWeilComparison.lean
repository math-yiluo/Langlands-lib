import Langlands.Correspondence.Laumon.ArtinSchreierWeilPullback
import Langlands.Correspondence.Laumon.WeilTensorDegreeZero

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Finite

variable {k : Type u} [Field k] [Finite k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

attribute [local instance] Fintype.ofFinite

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "A₂" => affineSpacePair PUnit k

/-- Data for comparing a condensed arithmetic sheaf with a native Weil sheaf over the same
finite-field scheme. -/
private structure KernelComparisonData (k : Type u) [Field k] [Finite k] (ℓ : ℕ)
    [Fact ℓ.Prime] where
  X : Scheme.{u}
  base : X ⟶ Spec (.of k)
  B : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1})
    (condensedRingObj (Profinite.padicAlgClRingObj ℓ) X)
  L : @ProEtaleWeilSheaf k _ _ ℓ _ X ⟨base⟩

private def KernelComparisonData.IsCompared : KernelComparisonData k ℓ → Prop
  | ⟨X, π, B, L⟩ =>
    letI : X.Over (Spec (.of k)) := ⟨π⟩
    Nonempty ((geometricFiberWeilLowerStar Λ π).obj B ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ X).obj L)

omit [Fact (ringChar k ≠ ℓ)] in
private theorem KernelComparisonData.isCompared_mk {X : Scheme.{u}}
    (π : X ⟶ Spec (.of k))
    {B : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)}
    {L : @ProEtaleWeilSheaf k _ _ ℓ _ X ⟨π⟩} :
    letI : X.Over (Spec (.of k)) := ⟨π⟩
    (KernelComparisonData.mk X π B L : KernelComparisonData k ℓ).IsCompared ↔
      Nonempty ((geometricFiberWeilLowerStar Λ π).obj B ≅
        (ProEtaleWeilSheaf.toCondensed k ℓ X).obj L) := Iff.rfl

set_option quotPrecheck false in
local notation:max "pairData" ψ:arg => (KernelComparisonData.mk A₂
    (A₂ ↘ Spec (.of k))
    (condensedArtinSchreierSheafOf Λ k A₂ (condensedFourierCharacter k ℓ ψ)
      (AffineSpace.stdPairing PUnit (Spec (.of k)))) (fourierKernel ψ).obj :
  KernelComparisonData k ℓ)

set_option quotPrecheck false in
local notation:max "planeData" ψ:arg => (KernelComparisonData.mk (fourierPlane k).left
    (fourierPlane k).hom (arithmeticFourierKernelSheaf ψ) (fourierKernel ψ).obj :
  KernelComparisonData k ℓ)

private theorem kernelComparisonData_eq (ψ : AddChar k (PadicAlgCl ℓ)) :
    (pairData ψ) = (planeData ψ) := rfl

private theorem comparisonOnPair (ψ : AddChar k (PadicAlgCl ℓ)) :
    (pairData ψ).IsCompared :=
  (KernelComparisonData.isCompared_mk (A₂ ↘ Spec (.of k))).mpr (arithmeticFourierKernelWeilComparisonOnPair ψ)

private theorem arithmeticFourierKernelWeilComparisonFor (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty ((geometricFiberWeilLowerStar Λ (fourierPlane k).hom).obj
        (arithmeticFourierKernelSheaf ψ) ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ (fourierPlane k).left).obj (fourierKernel ψ).obj) :=
  (KernelComparisonData.isCompared_mk (fourierPlane k).hom).mp
    ((congrArg KernelComparisonData.IsCompared (kernelComparisonData_eq ψ)).mp (comparisonOnPair ψ))

end Finite

private theorem ofFintypeOfFinite {α : Type u} [Finite α] (predicate : Fintype α → Prop)
    (I : Fintype α) (h : predicate (Fintype.ofFinite α)) : predicate I :=
  (congrArg predicate (Subsingleton.elim (Fintype.ofFinite α) I)).mp h

/-- The arithmetic and native Fourier kernels have isomorphic condensed Weil realizations on
the product line before placement in degree zero. -/
theorem arithmeticFourierKernelWeilComparison
    {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty ((geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ) (fourierPlane k).hom).obj
        (arithmeticFourierKernelSheaf ψ) ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ (fourierPlane k).left).obj (fourierKernel ψ).obj) :=
  ofFintypeOfFinite (fun I ↦
    letI : Fintype k := I
    Nonempty ((geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ) (fourierPlane k).hom).obj
        (arithmeticFourierKernelSheaf ψ) ≅
      (ProEtaleWeilSheaf.toCondensed k ℓ (fourierPlane k).left).obj (fourierKernel ψ).obj))
    inferInstance (arithmeticFourierKernelWeilComparisonFor ψ)

end Langlands.Henniart.Laumon
