import Langlands.Correspondence.Laumon.LocalFourierFiniteTargetPhaseLift
import Langlands.Correspondence.Laumon.LocalFourierZeroInfinityGlobalReduction
import Langlands.Correspondence.Laumon.LocalFourierLisseLiftInputs
import Langlands.Correspondence.Laumon.FourierLineFinitePointsProof
import Langlands.Correspondence.Laumon.ArithmeticTateTensorInverse

/-!
# The second transform of `j_!F` at the origin from the phase at infinity

For a lisse sheaf `F` on `𝔾_m` tame at `∞`, Laumon (1987), (2.5.6), printed p. 169, first
display, identifies the vanishing cycles at the origin of the second Fourier transform of `j_!F`
with `F^(∞',0)` of the restriction of the first transform to the punctured trait at `∞'`. This
module derives that identification, in the form `LocalFourierInfinityZeroGlobalStatement`, from
the finite-target phase statement `LocalFourierFiniteTargetPhaseLiftStatement` applied to the
perverse complexes `K = 𝓕ψ(j_!F[1])`, and the inversion formula
`ArithmeticFourierInversionStatement`, which makes the stalk of `𝓕ψ(K)` at the origin vanish
(`LocalFourierInfinityZeroGlobalReductionStatement`, proved by
`localFourierInfinityZeroGlobalReduction`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Origin

variable (k : Type u) [Field k]

/-- The reflection `x ↦ -x` fixes the origin of the line. -/
theorem fourierOrigin_comp_fourierNegation :
    fourierOrigin k ≫ fourierNegation k = fourierOrigin k := by
  ext1
  exact AffineSpace.zeroSection_comp_neg _ _

/-- The origin does not meet `𝔾_m`. -/
theorem disjoint_range_gmOpen_origin :
    Disjoint (Set.range (gmOpen k).ι.base) (Set.range (fourierOrigin k).left.base) := by
  rw [Set.disjoint_left]
  rintro _ ⟨y, rfl⟩ ⟨x, hx⟩
  have h0 : rationalPointHom k 0 = (fourierOrigin k).left := by
    rw [rationalPointHom, map_zero]
    rfl
  have hx' : (fourierOrigin k).left.base x = fourierPoint k 0 := by
    rw [fourierPoint, h0, Subsingleton.elim (α := PrimeSpectrum k) x (IsLocalRing.closedPoint k)]
    rfl
  apply fourierPoint_zero_not_mem_gmOpen k
  rw [← hx', hx]
  exact (Scheme.Opens.range_ι (gmOpen k)).subset ⟨y, rfl⟩

end Origin

section Stalk

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- The stalk at the origin of `j_!F[1]` vanishes. -/
theorem isZero_origin_zeroExtendedShift (F : LisseSheaf ℓ (gmOpen k)) :
    IsZero ((boundedConstructibleUpperStar Λ ℓ (fourierOrigin k)).obj
      ((shiftFunctor _ (1 : ℤ)).obj ((gmZeroExtensionFunctor k ℓ).obj F))) := by
  refine IsZero.of_full_of_faithful_of_isZero (boundedConstructible _).ι _ ?_
  change IsZero (L(((fourierOrigin k).left)^*⟦Λ⟧).obj
    ((boundedConstructible _).ι.obj
      ((shiftFunctor _ (1 : ℤ)).obj ((gmZeroExtensionFunctor k ℓ).obj F))))
  refine IsZero.of_iso ?_ (L(((fourierOrigin k).left)^*⟦Λ⟧).mapIso
    (((boundedConstructible _).ι.commShiftIso (1 : ℤ)).app ((gmZeroExtensionFunctor k ℓ).obj F)) ≪≫
    (L(((fourierOrigin k).left)^*⟦Λ⟧).commShiftIso (1 : ℤ)).app _)
  exact (shiftFunctor _ (1 : ℤ)).map_isZero
    (isZero_leftDerivedUpperStar_obj_openImmersionLowerShriek_of_disjoint Λ (gmOpen k).ι
      (fourierOrigin k).left (disjoint_range_gmOpen_origin k) _)

/-- The stalk at the origin of `a^*(j_!F[1])(-1)`, the target of the inversion formula, vanishes:
pullback is strong monoidal, the Tate twist is tensor-invertible and the reflection fixes the
origin. -/
theorem isZero_origin_inversionTarget (F : LisseSheaf ℓ (gmOpen k)) :
    IsZero ((boundedConstructibleUpperStar Λ ℓ (fourierOrigin k)).obj
      ((boundedConstructibleUpperStar Λ ℓ (fourierNegation k)).obj
          ((shiftFunctor _ (1 : ℤ)).obj ((gmZeroExtensionFunctor k ℓ).obj F)) ⊗
        boundedConstructibleTateTwist ℓ (fourierLine k) (-1) 0)) := by
  let G := boundedConstructibleUpperStar Λ ℓ (fourierOrigin k)
  let W := G.obj (boundedConstructibleTateTwist ℓ (fourierLine k) (-1) 0)
  let W' := G.obj (boundedConstructibleTateTwist ℓ (fourierLine k) 1 0)
  let e' : W' ⊗ W ≅ 𝟙_ _ := Functor.Monoidal.μIso G _ _ ≪≫
    G.mapIso (boundedConstructibleTateTwistTensorNegIso ℓ (fourierLine k) 0) ≪≫
    (Functor.Monoidal.εIso G).symm
  let E := tensorRightEquivalenceOfTensorIso (β_ W W' ≪≫ e') e'
  refine IsZero.of_iso ?_ (Functor.Monoidal.μIso G _ _).symm
  change IsZero (E.functor.obj _)
  refine E.functor.map_isZero ?_
  refine IsZero.of_iso ?_ ((boundedConstructibleUpperStarComp Λ ℓ (fourierOrigin k)
    (fourierNegation k)).app _).symm
  rw [fourierOrigin_comp_fourierNegation]
  exact isZero_origin_zeroExtendedShift k ℓ F

end Stalk

section Output

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (ψ : AddChar k (PadicAlgCl ℓ))

local notation "Λ" => Profinite.padicAlgClRingObj ℓ

/-- `𝓗⁻¹(𝓕ψ(K[1]))|η_e ≅ 𝓗⁰(𝓕ψ(K))|η_e`, naturally in the bounded constructible complex `K`. -/
def fourierShiftedEndIso (e : FourierEnd) :
    shiftFunctor Dᵇc((fourierLine k).left)⟦Λ⟧ (1 : ℤ) ⋙
        boundedConstructibleArithmeticFourier k ℓ ψ ⋙ lineEndCohomologyFunctor k ℓ e (-1) ≅
      boundedConstructibleArithmeticFourier k ℓ ψ ⋙ lineEndCohomologyFunctor k ℓ e 0 :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (arithmeticFourierShiftIso k ℓ ψ)
      (lineEndCohomologyFunctor k ℓ e (-1)) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (boundedConstructibleArithmeticFourier k ℓ ψ)
      (lineEndCohomologyShiftIso k ℓ e)

/-- `𝓗⁻¹(𝓕ψ(𝓕ψ(j_!F[1])))|η₀ ≅ 𝓗⁰(𝓕ψ(𝓕ψ(j_!F)))|η₀`, naturally in the lisse sheaf `F` on
`𝔾_m`. -/
def gmFourierSquareShiftedZeroIso :
    gmZeroExtensionFunctor k ℓ ⋙ shiftFunctor _ (1 : ℤ) ⋙
        boundedConstructibleArithmeticFourier k ℓ ψ ⋙ boundedConstructibleArithmeticFourier k ℓ ψ ⋙
        lineEndCohomologyFunctor k ℓ .zero (-1) ≅
      gmFourierSquareZeroFunctor k ℓ ψ :=
  Functor.isoWhiskerLeft (gmZeroExtensionFunctor k ℓ)
    ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (arithmeticFourierShiftIso k ℓ ψ)
        (boundedConstructibleArithmeticFourier k ℓ ψ ⋙ lineEndCohomologyFunctor k ℓ .zero (-1)) ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (boundedConstructibleArithmeticFourier k ℓ ψ)
        (fourierShiftedEndIso k ℓ ψ .zero))

end Output

/-- **The second transform of `j_!F` at the origin from the phase at infinity** (Laumon (1987),
(2.5.6), first display, printed p. 169, from (2.3.2.1) (iii), (2.4.2.1) (ii) and the inversion
formula (1.2.2.1), (1.2.2.3)). `LocalFourierFiniteTargetPhaseLiftStatement`, at the universes of
the category of lisse sheaves on `𝔾_m` tame at `∞`, and the inversion formula
`ArithmeticFourierInversionStatement` imply `LocalFourierInfinityZeroGlobalStatement`: for a
nontrivial `ψ`, every compatible system `S` and every lisse sheaf `F` on `𝔾_m` tame at `∞`,
`𝓗⁰(𝓕ψ(𝓕ψ(j_!F)))|η₀` lifts `F^(∞',0)` of `𝓗⁰(𝓕ψ(j_!F))|η'_∞'`, naturally in `F`. -/
def LocalFourierInfinityZeroGlobalReductionStatement : Prop :=
  LocalFourierFiniteTargetPhaseLiftStatement.{u, u + 2, u + 1} →
    ArithmeticFourierInversionStatement.{u} → LocalFourierInfinityZeroGlobalStatement.{u}

/-- The finite-target phase statement, applied on the lisse sheaves `F` on `𝔾_m` tame at `∞` to
the perverse complexes `K = 𝓕ψ(j_!F[1])`, whose transforms have zero stalk at the origin by the
inversion formula, gives a lift by `F ↦ 𝓗⁻¹(𝓕ψ(𝓕ψ(j_!F[1])))|η₀` on the inputs
`F ↦ 𝓗⁻¹(𝓕ψ(j_!F[1]))|η'_∞'`. The degree shifts carry it to the inputs and the functor of
`LocalFourierInfinityZeroGlobalStatement`. -/
theorem localFourierInfinityZeroGlobalReduction :
    LocalFourierInfinityZeroGlobalReductionStatement.{u} := by
  intro hT hinv k _ _ ℓ _ _ ψ hψ S
  obtain ⟨⟨α⟩, -⟩ := hinv k ℓ ψ hψ
  let ι := (gmTameAtInfinity k ℓ).ι
  have h := hT k ℓ ψ hψ S (gmTameAtInfinity k ℓ).FullSubcategory
    (ι ⋙ gmZeroExtensionFunctor k ℓ ⋙ shiftFunctor _ (1 : ℤ) ⋙
      boundedConstructibleArithmeticFourier k ℓ ψ)
    (fun X => isCurvePerverse_fourier_zeroExtendedShift k ℓ zeroExtensionPerverse ψ hψ X.obj)
    (fun X => (isZero_origin_inversionTarget k ℓ X.obj).of_iso
      ((boundedConstructibleUpperStar _ ℓ (fourierOrigin k)).mapIso (α.app _)))
  exact (h.ofInputIso (Functor.isoWhiskerLeft ι (gmFourierShiftedDualInfinityIso k ℓ ψ))).ofIso
    (Functor.isoWhiskerLeft ι (gmFourierSquareShiftedZeroIso k ℓ ψ))

end Langlands.Henniart.Laumon
