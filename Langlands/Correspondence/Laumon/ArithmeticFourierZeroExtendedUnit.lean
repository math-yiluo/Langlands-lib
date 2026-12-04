import Langlands.Correspondence.Laumon.ArithmeticKummerFourierPunctured
import Langlands.Correspondence.Laumon.ArithmeticFourierOrigin
import Langlands.Correspondence.Laumon.ArithmeticFourierOriginFibre
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleTriangulatedBasic
import WeilConjectures.TraceFormula.OpenClosedTriangle
import WeilConjectures.Mathlib.CategoryTheory.Triangulated.TriangleShift

/-!
# Fourier transform of the zero-extended unit on the punctured target

Let `k` be a finite field, `ℓ` a prime different from its characteristic, and
`ψ` a nontrivial additive character of `k` with values in `Q̄ℓ`. For the
open–closed triangle of the constant unit on the affine line, Fourier
transform followed by restriction to the punctured target kills the middle
term (this uses `ψ ≠ 1`). The punctual term transforms to the unit shifted by
`[1]`. Thus the transform of the zero extension of the unit is constant on
the punctured target in degree zero.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory Pretriangulated
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ
local notation "A" => fourierLine k
local notation "j" => fourierPuncturedInclusion k
local notation "i" => fourierOrigin k

/-- A triangulated functor, with its commutation with the shift given through the
triangulation hypothesis, sends distinguished triangles to distinguished triangles. -/
theorem mapTriangle_mem_distTriang_of_isTriangulated {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] [HasZeroObject C] [HasZeroObject D] [Preadditive C]
    [Preadditive D] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]
    {F : C ⥤ D} {cs : F.CommShift ℤ} (h : F.IsTriangulated) (T : Triangle C)
    (hT : T ∈ distTriang C) : F.mapTriangle.obj T ∈ distTriang D := by
  have := h
  exact F.map_distinguished T hT

set_option maxHeartbeats 1000000 in
/-- The transform of the extension by zero of the unshifted unit is the
unshifted unit after restriction to the punctured target. -/
theorem nonempty_arithmeticFourier_zeroExtendedUnit_puncturedIso (ψ : AddChar k (PadicAlgCl ℓ))
    (hψ : ψ ≠ 1) :
    Nonempty ((boundedConstructibleUpperStar Λ ℓ j).obj
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj
        ((boundedConstructibleLowerShriek ℓ j).obj (𝟙_ _))) ≅ 𝟙_ _) := by
  let L := arithmeticFourierKernel k ℓ ψ
  let U := boundedConstructibleUpperStar Λ ℓ j
  let J := boundedConstructibleLowerShriek ℓ j
  let I := boundedConstructibleUpperStar Λ ℓ i
  let P := boundedConstructibleLowerStar ℓ i
  let A₁ := boundedConstructibleUpperStar Λ ℓ (fourierFirstProjection k)
  let S := boundedConstructibleLowerShriekOfCompactification ℓ (f := fourierSecondProjection k)
    (fourierProjectionCompactification k)
  let M : Dᵇc((A).left)⟦Λ⟧ := 𝟙_ _
  -- The Fourier transform followed by restriction, as a composite of functors.
  let Q := A₁ ⋙ tensorRight L ⋙ S ⋙ shiftFunctor _ (1 : ℤ) ⋙ U
  have : IsClosedImmersion (i).left := inferInstanceAs (IsClosedImmersion (affineLine.zero k))
  obtain ⟨δ, hδ⟩ := exists_distTriang_openClosed_boundedConstructible ℓ
    («j» := j) («i» := i) (isCompl_fourierOrigin_punctured k).symm M
  have h₁ := A₁.map_distinguished _ hδ
  have h₂ := mapTriangle_mem_distTriang_of_isTriangulated
    (isTriangulated_boundedConstructible_tensorRight L) _ h₁
  have h₃ := S.map_distinguished _ h₂
  have h₄ := (shiftFunctor _ (1 : ℤ)).map_distinguished _ h₃
  have h₅ := U.map_distinguished _ h₄
  have hZ : IsZero (U.obj ((boundedConstructibleArithmeticFourier k ℓ ψ).obj M)) :=
    isZero_arithmeticFourier_constant_punctured k ℓ ψ hψ
  have hI := (Triangle.isZero₂_iff_isIso₃ _ h₅).1 hZ
  let e₁ : J.obj (U.obj M) ≅ J.obj (𝟙_ _) := J.mapIso (Functor.Monoidal.εIso U).symm
  let e₃ : Q.obj (P.obj (I.obj M)) ≅ (shiftFunctor _ (1 : ℤ)).obj (𝟙_ _) :=
    Q.mapIso (P.mapIso (Functor.Monoidal.εIso I).symm) ≪≫
      U.mapIso (arithmeticFourierPunctualIso k ℓ ψ) ≪≫
      (U.commShiftIso (1 : ℤ)).app (𝟙_ _) ≪≫
      (shiftFunctor _ (1 : ℤ)).mapIso (Functor.Monoidal.εIso U).symm
  exact ⟨Q.mapIso e₁.symm ≪≫
    (Functor.FullyFaithful.ofFullyFaithful (shiftFunctor _ (1 : ℤ))).preimageIso
      ((@asIso _ _ _ _ _ hI).symm ≪≫ e₃)⟩

/-- The transform of the extension by zero of the unshifted unit is the
unshifted unit after restriction to the punctured target. -/
def arithmeticFourier_zeroExtendedUnit_puncturedIso (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    (boundedConstructibleUpperStar Λ ℓ j).obj
      ((boundedConstructibleArithmeticFourier k ℓ ψ).obj
        ((boundedConstructibleLowerShriek ℓ j).obj (𝟙_ _))) ≅ 𝟙_ _ :=
  Classical.choice (nonempty_arithmeticFourier_zeroExtendedUnit_puncturedIso k ℓ ψ hψ)

end Langlands.Henniart.Laumon
