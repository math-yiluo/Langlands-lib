import Langlands.Correspondence.Laumon.ArithmeticGaussProduct
import Langlands.Correspondence.Laumon.ArithmeticKummerPoint
import Langlands.Correspondence.Laumon.ArithmeticGaussDegreeZero
import Langlands.Correspondence.Laumon.GeometricPointInvertible
import Langlands.Correspondence.Laumon.GeometricTateTwistTrivial

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

local notation "𝐐[" l "]" => Profinite.padicAlgClRingObj l

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
variable (n : ℕ) [NeZero n] {ζ₀ : k} (hζ₀ : IsPrimitiveRoot ζ₀ n)

local notation "π" => (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) :
  Spec (CommRingCat.of (AlgebraicClosure k)) ⟶ Spec (CommRingCat.of k))

local notation "PtMod" =>
  CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology (Spec (CommRingCat.of (AlgebraicClosure k)))) Ab)
    (condensedRingObj 𝐐[ℓ] (Spec (CommRingCat.of (AlgebraicClosure k))))

set_option quotPrecheck false in
local notation "Lπ" => (CondensedRing.upperStar 𝐐[ℓ] π).leftDerivedFunctor

/-- Over the algebraic closure, the tensor product of the Gauss lines of a nontrivial character
and of its inverse, for a nontrivial additive character, is the unit. The isomorphism depends on
a chosen `n`-th root `z` of `-1`. -/
def geometricGaussProductIso (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (ψ : AddChar k (PadicAlgCl ℓ)) (hχ : χ ≠ 1) (hψ : ψ ≠ 1)
    (z : AlgebraicClosure k) (hz : z ^ n = -1) :
    (Lπ).obj (gaussLine k ℓ n hζ₀ χ⁻¹ ψ) ⊗ (Lπ).obj (gaussLine k ℓ n hζ₀ χ ψ) ≅ 𝟙_ _ :=
  ((Lπ).mapIso (boundedConstructibleGaussLineObjIso k ℓ n hζ₀ χ⁻¹ ψ).symm ⊗ᵢ
      (Lπ).mapIso (boundedConstructibleGaussLineObjIso k ℓ n hζ₀ χ ψ).symm) ≪≫
    Functor.Monoidal.μIso Lπ _ _ ≪≫
    (Lπ).mapIso ((boundedConstructible _).ι.mapIso
      (boundedConstructibleGaussProductIso k ℓ n hζ₀ χ ψ hχ hψ)) ≪≫
    (Functor.Monoidal.μIso Lπ _ _).symm ≪≫
    (geometricKummerNegativeOnePointIso k ℓ n hζ₀ χ z hz ⊗ᵢ
      geometricTateTwistZeroIso k ℓ (-1)) ≪≫ λ_ _

/-- The pullback to the algebraic closure of the Gauss line of a nontrivial character and a
nontrivial additive character is the regular module placed in degree zero. -/
theorem nonempty_gaussLine_geometric_iso (χ : AddChar (ZMod n) (PadicAlgCl ℓ))
    (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) (hχ : χ ≠ 1) :
    Nonempty ((CondensedRing.upperStar (Profinite.padicAlgClRingObj ℓ)
        (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))))).leftDerivedFunctor.obj
        (gaussLine k ℓ n hζ₀ χ ψ) ≅
      (DerivedCategory.singleFunctor _ 0).obj (CategoryTheory.Mod.regular
        (condensedRingObj (Profinite.padicAlgClRingObj ℓ)
          (Spec (.of (AlgebraicClosure k)))))) := by
  let : Fact (ringChar k).Prime := ⟨CharP.char_is_prime k (ringChar k)⟩
  have hc : ringChar k = ringChar (AlgebraicClosure k) :=
    Algebra.ringChar_eq k (AlgebraicClosure k)
  let : Fact (ringChar (AlgebraicClosure k)).Prime := ⟨hc ▸ Fact.out⟩
  let : Fact (ringChar (AlgebraicClosure k) ≠ ℓ) := ⟨hc ▸ Fact.out⟩
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : AlgebraicClosure k) (NeZero.pos n)
  have hP : boundedConstructible _ ((Lπ).obj (gaussLine k ℓ n hζ₀ χ⁻¹ ψ)) :=
    (boundedConstructible _).prop_of_iso
      ((Lπ).mapIso (boundedConstructibleGaussLineObjIso k ℓ n hζ₀ χ⁻¹ ψ))
      (boundedConstructible_leftDerivedUpperStar_obj_of_scheme 𝐐[ℓ] π _
        (boundedConstructibleGaussLine k ℓ n hζ₀ χ⁻¹ ψ).property)
  have hP' : boundedConstructible _ ((Lπ).obj (gaussLine k ℓ n hζ₀ χ ψ)) :=
    (boundedConstructible _).prop_of_iso
      ((Lπ).mapIso (boundedConstructibleGaussLineObjIso k ℓ n hζ₀ χ ψ))
      (boundedConstructible_leftDerivedUpperStar_obj_of_scheme 𝐐[ℓ] π _
        (boundedConstructibleGaussLine k ℓ n hζ₀ χ ψ).property)
  obtain ⟨m, m', hm, ⟨f⟩, ⟨f'⟩⟩ := exists_iso_shift_tensorUnit_of_tensor_iso hP hP'
    (geometricGaussProductIso k ℓ n hζ₀ χ ψ hχ hψ z hz ≪≫
      ((shiftFunctorZero (DerivedCategory PtMod) ℤ).app _).symm)
  have h0 : ¬ IsZero ((DerivedCategory.singleFunctor _ 0).obj (CategoryTheory.Mod.regular
      (condensedRingObj 𝐐[ℓ] (Spec (CommRingCat.of (AlgebraicClosure k)))))) := fun h ↦
    not_isZero_shift_tensorUnit ℓ (AlgebraicClosure k) 0
      (h.of_iso ((shiftFunctorZero (DerivedCategory PtMod) ℤ).app _ ≪≫ (DerivedCategory.singleFunctorObjUnitIso PtMod).symm))
  have h₁ := gaussLine_geometric_shift_le k ℓ n hζ₀ χ⁻¹ ψ hψ m
    (f ≪≫ (shiftFunctor (DerivedCategory PtMod) m).mapIso (DerivedCategory.singleFunctorObjUnitIso PtMod).symm) h0
  have h₂ := gaussLine_geometric_shift_le k ℓ n hζ₀ χ ψ hψ m'
    (f' ≪≫ (shiftFunctor (DerivedCategory PtMod) m').mapIso (DerivedCategory.singleFunctorObjUnitIso PtMod).symm) h0
  obtain rfl : m' = 0 := by lia
  exact ⟨f' ≪≫ (shiftFunctorZero (DerivedCategory PtMod) ℤ).app _ ≪≫ (DerivedCategory.singleFunctorObjUnitIso PtMod).symm⟩

end Langlands.Henniart.Laumon
