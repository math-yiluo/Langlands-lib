import Langlands.Shimura.PEL.HarrisKottwitzPrimeToLevelPresheaf
import Langlands.Shimura.Unitary.HarrisPrimeAdelicLevels
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Yoneda

/-! # Integral representability of the prime-to-`p` Harris moduli problem

Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5 (1992),
§5, printed pp. 389–392, and §6, printed p. 392. At every sufficiently small tame level the
integral PEL moduli problem is represented by a scheme smooth, separated and of finite type over
`𝒪_K ⊗ ℤ_(p)`, and the tame level maps are finite étale. This file packages these assertions
as propositions for `WithAwayLevel.classTowerPresheaf`.
See `HarrisKottwitzIntegralRepresentability.md`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

set_option autoImplicit false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} (D : CentralSimpleUnitaryData E K A n) (p : ℕ)

/-! ## Sufficiently small tame levels -/

/-- A tame level `K^p` is sufficiently small when, at some finite place `w` not above `p`,
every element of `K^p` whose component at `w` has finite order has trivial component at `w`.
This is `AlgebraInvolution.PrimeToLevelSufficientlySmall` for the rational involution of `D`,
the condition the Library uses for the rational Harris levels. -/
def TameLevelSufficientlySmall (U : TameLevel D p) : Prop :=
  D.rationalInvolution.PrimeToLevelSufficientlySmall p U

variable {D p}

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] in
/-- Sufficient smallness passes to every smaller tame level. -/
theorem TameLevelSufficientlySmall.mono {U W : TameLevel D p}
    (hW : TameLevelSufficientlySmall D p W) (hUW : U.subgroup ≤ W.subgroup) :
    TameLevelSufficientlySmall D p U :=
  AlgebraInvolution.PrimeToLevelSufficientlySmall.mono hW hUW

/-! ## Representing schemes -/

variable {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p) (P : Prerequisites.{0})
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- The integral moduli functor at the tame level `U`:
`Y ↦ ((classTowerPresheaf …).obj Y).obj U` on locally Noetherian `𝒪_K ⊗ ℤ_(p)`-schemes. -/
abbrev integralLevelFunctor (U : TameLevel D p) : (PrimeLocalBases K p)ᵒᵖ ⥤ Type 1 :=
  (WithAwayLevel.classTowerPresheaf Dat P hAway compatibility).flip.obj U

/-- A representing object of the integral moduli functor at the tame level `U`: a locally
Noetherian scheme over `𝒪_K ⊗ ℤ_(p)` and a natural isomorphism from its functor of points,
lifted to `Type 1`, to the moduli functor. -/
structure IntegralRepresentation (U : TameLevel D p) where
  /-- The representing scheme with its structure morphism to `Spec (𝒪_K ⊗ ℤ_(p))`. -/
  scheme : PrimeLocalBases K p
  /-- The natural isomorphism from the functor of points of `scheme`. -/
  represents : uliftYoneda.{1}.obj scheme ≅ integralLevelFunctor Dat P hAway compatibility U

namespace IntegralRepresentation

variable {Dat P hAway compatibility} {U W : TameLevel D p}

/-- The structure morphism `𝒮 ⟶ Spec (𝒪_K ⊗ ℤ_(p))` of the representing scheme. -/
abbrev structureMap (R : IntegralRepresentation Dat P hAway compatibility U) :
    R.scheme.obj.left ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)) :=
  R.scheme.obj.hom

/-- The universal class: the element of the moduli functor at `𝒮` corresponding to the
identity of `𝒮` under the representing isomorphism. -/
def universalClass (R : IntegralRepresentation Dat P hAway compatibility U) :
    ((WithAwayLevel.classTowerPresheaf Dat P hAway compatibility).obj (op R.scheme)).obj U :=
  uliftYonedaEquiv.{1} R.represents.hom

/-- The representing isomorphism sends a morphism `g : Y ⟶ 𝒮` to the pullback of the
universal class along `g`. -/
theorem represents_hom_app (R : IntegralRepresentation Dat P hAway compatibility U)
    {Y : PrimeLocalBases K p} (g : Y ⟶ R.scheme) :
    R.represents.hom.app (op Y) (ULift.up g) =
      ((WithAwayLevel.classTowerPresheaf Dat P hAway compatibility).map g.op).app U
        R.universalClass := by
  have hR : uliftYonedaEquiv.{1}.symm R.universalClass = R.represents.hom :=
    uliftYonedaEquiv.symm_apply_apply _
  rw [← hR]
  rfl

/-- The morphism of representing schemes induced by an arrow `f : U ⟶ W` of tame levels: the
unique morphism whose functor of points is the level map of the moduli functors. -/
def levelMap (RU : IntegralRepresentation Dat P hAway compatibility U) (f : U ⟶ W)
    (RW : IntegralRepresentation Dat P hAway compatibility W) : RU.scheme ⟶ RW.scheme :=
  (ULiftYoneda.fullyFaithful.{1} (PrimeLocalBases K p)).preimage
    (RU.represents.hom ≫
      (WithAwayLevel.classTowerPresheaf Dat P hAway compatibility).flip.map f ≫
        RW.represents.inv)

/-- The functor of points of `levelMap` is the level map of the moduli functors, transported
along the representing isomorphisms. -/
theorem uliftYoneda_map_levelMap (RU : IntegralRepresentation Dat P hAway compatibility U)
    (f : U ⟶ W) (RW : IntegralRepresentation Dat P hAway compatibility W) :
    uliftYoneda.{1}.map (RU.levelMap f RW) =
      RU.represents.hom ≫
        (WithAwayLevel.classTowerPresheaf Dat P hAway compatibility).flip.map f ≫
          RW.represents.inv :=
  (ULiftYoneda.fullyFaithful.{1} (PrimeLocalBases K p)).map_preimage _

end IntegralRepresentation

/-! ## The statements -/

/-- **Representability and smoothness (Kottwitz 1992, §5, pp. 391–392).** At every
sufficiently small tame level `U`, the integral moduli functor has a representing
scheme, and the structure morphism of every representing scheme is smooth, separated, locally
of finite type and quasi-compact. -/
def IntegralRepresentabilityStatement : Prop :=
  ∀ U : TameLevel D p, TameLevelSufficientlySmall D p U →
    Nonempty (IntegralRepresentation Dat P hAway compatibility U) ∧
      ∀ R : IntegralRepresentation Dat P hAway compatibility U,
        Smooth R.structureMap ∧ IsSeparated R.structureMap ∧
          LocallyOfFiniteType R.structureMap ∧ QuasiCompact R.structureMap

/-- **Finite étale level maps (Kottwitz 1992, §6, p. 392).** For every arrow
`f : U ⟶ W` of tame levels between sufficiently small levels, and all representing schemes at
`U` and `W`, the induced morphism of representing schemes is finite and étale. The arrows
include the inclusions of levels and the translations by elements of the tame group. -/
def IntegralLevelMapFiniteEtaleStatement : Prop :=
  ∀ ⦃U W : TameLevel D p⦄ (f : U ⟶ W), TameLevelSufficientlySmall D p U →
    TameLevelSufficientlySmall D p W →
    ∀ (RU : IntegralRepresentation Dat P hAway compatibility U)
      (RW : IntegralRepresentation Dat P hAway compatibility W),
      IsFinite (RU.levelMap f RW).hom.left ∧ Etale (RU.levelMap f RW).hom.left

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
