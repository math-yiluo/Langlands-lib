import Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentabilityExistenceProof
import Langlands.Shimura.PEL.HarrisKottwitzTraitLocalWeight
import Langlands.Shimura.PEL.HarrisKottwitzPlaceSpecialTorsor
import Langlands.Geometry.EtaleFirstLegFrobeniusFixedLocus
import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetzReduction
import Batteries.Tactic.OpenPrivate

/-! # Finite geometric fixed points for an étale first leg -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open scoped MonoidalCategory CategoryTheory.Functor CategoryTheory.Obj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Shimura.PEL.KottwitzPointCount

open private equalizerFixedLocus from
  Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetzReduction

section Geometric

variable {k₀ k : Type} [Field k₀] [Finite k₀] [Field k] [Algebra k₀ k] [IsAlgClosed k]
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]
  (a b : Y ⟶ X) [Etale a.left] (F : X ⟶ X)

/-- The geometric fixed points expressed as rational points over the base field. -/
def fixedPointOverEquiv :
    fixedPoints X.hom a.left b.left F.left ≃ {y : RationalPoint Y // y ≫ a = y ≫ b ≫ F} where
  toFun y := ⟨Over.homMk y.1 (by rw [← Over.w a]; exact y.2.1),
    Over.OverMorphism.ext (y.2.2.trans (Category.assoc _ _ _))⟩
  invFun y := ⟨y.1.left, by rw [Over.w a]; exact Over.w y.1, by
    have h := congrArg Over.Hom.left y.2
    exact h.trans (Category.assoc _ _ _).symm⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Over.OverMorphism.ext rfl)

/-- The coefficient-free finiteness conclusion for a positive twist, valid
for separated finite-type source and target without properness. -/
theorem finite_fixedPoints_of_pullback {X₀ : Scheme} {f₀ : X₀ ⟶ Spec (.of k₀)}
    {pr : X.left ⟶ X₀} (hX : IsPullback pr X.hom f₀ (Spec.algebraMap k₀ k))
    {m : ℕ} (hm : 0 < m)
    (hF : F.left ≫ pr = pr ≫ End.asHom (End.of f₀.modelFrobenius ^ m)) :
    Finite (fixedPoints X.hom a.left b.left F.left) := by
  let Φ : X ⟶ X := Over.homMk
    (hX.lift (pr ≫ f₀.modelFrobenius) X.hom
      (by rw [Category.assoc, Scheme.Hom.modelFrobenius_comp, hX.w])) (hX.lift_snd _ _ _)
  have hΦpr : Φ.left ≫ pr = pr ≫ f₀.modelFrobenius := hX.lift_fst _ _ _
  have hΦ : IsModelFrobenius Φ f₀ pr :=
    ⟨hX, f₀.modelFrobenius, f₀.isFrobenius_modelFrobenius, hΦpr⟩
  have hpow : F = frobeniusIterate Φ m := by
    apply Over.OverMorphism.ext
    apply hX.hom_ext
    · rw [frobeniusIterate_left, hF]
      exact (End.asHom_pow_comp_eq_comp_asHom_pow hΦpr m).symm
    · rw [Over.w, Over.w]
  obtain ⟨ℓ, hℓ, hprime⟩ := Nat.exists_infinite_primes (ringChar k + 1)
  let : Fact ℓ.Prime := ⟨hprime⟩
  let : Fact (ringChar k ≠ ℓ) := ⟨by omega⟩
  let : Fact (ringChar k).Prime :=
    ⟨Algebra.ringChar_eq k₀ k ▸ FiniteField.ringChar_prime k₀⟩
  let K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧ := 𝟙_ _
  let c : Correspondence ℓ K := { C := Y, c₁ := a, c₂ := b ≫ F, u := 0 }
  let : Etale c.c₁.left := inferInstanceAs (Etale a.left)
  have h₂ : c.c₂ = b ≫ frobeniusIterate Φ m := congrArg (b ≫ ·) hpow
  let : Finite c.FixedRationalPoints :=
    (equalizerFixedLocus c).finite_fixedRationalPoints_of_etale_frobenius hΦ hm h₂
  exact Finite.of_injective (β := c.FixedRationalPoints) _ (fixedPointOverEquiv a b F).injective

end Geometric

open NumberField IsDedekindDomain IsLocalRing
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.CentralSimpleUnitaryData
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option quotPrecheck false

section Trait
variable {K : Type} [Field K] [NumberField K]
  {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove K (rationalPrimePlace p))
  {X Y : Over (Spec (.of (CMIntegralTraitRing v.1)))} (a b : Y ⟶ X)
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom] [Etale a.left]
local notation "q" Z:max => placeGeometricSpecialToResidueClosure v.1 (Z).hom
local notation "κ" => LocalResidueClosure v.1

/-- The geometric fixed points over the trait are finite for a positive
Frobenius power if the first leg is étale. -/
theorem finite_traitCorrespondenceFixedPoints {m : ℕ} (hm : 0 < m) :
    Finite (traitCorrespondenceFixedPoints v a b m) := by
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed (ResidueField (CMIntegralTraitRing v.1))
  let X' := Over.mk (q X)
  let Y' := Over.mk (q Y)
  let : LocallyOfFiniteType X'.hom := inferInstanceAs (LocallyOfFiniteType (q X))
  let : QuasiCompact X'.hom := inferInstanceAs (QuasiCompact (q X))
  let : IsSeparated X'.hom := inferInstanceAs (IsSeparated (q X))
  let : LocallyOfFiniteType Y'.hom := inferInstanceAs (LocallyOfFiniteType (q Y))
  let : QuasiCompact Y'.hom := inferInstanceAs (QuasiCompact (q Y))
  let : IsSeparated Y'.hom := inferInstanceAs (IsSeparated (q Y))
  let lift := fun d : Y ⟶ X => (Over.homMk (geometricLevelMap v d)
    (placeGeometricSpecialFibreMap_snd v.1 _ _ d.left (Over.w d)) : Y' ⟶ X')
  let F : X' ⟶ X' := Over.homMk (placeGeometricSpecialFrobenius v.1 X.hom m)
    (placeGeometricSpecialFrobenius_residue v.1 X.hom m)
  let : Etale (lift a).left := MorphismProperty.of_isPullback (P := @Etale)
    (placeGeometricSpecialFibreMap_isPullback v.1 X.hom Y.hom a.left (Over.w a)) inferInstance
  exact finite_fixedPoints_of_pullback (lift a) (lift b) F
    (placeGeometricSpecial_isPullback v.1 X.hom) hm (placeGeometricSpecialFrobenius_closed v.1 X.hom m)

end Trait

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K] [IsCMField K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {F₀ : Type} [Field F₀] [NumberField F₀] [IsCMField F₀]
  [Algebra.IsQuadraticExtension ℚ F₀] [Algebra F₀ K] {τ₀ : F₀ →+* ℂ}
  {C : HarrisSignatureCharts D.toSecondKindInvolution n
    (harrisCMSection E (algebraMap F₀ K) τ₀)}
  {p : ℕ} [Fact p.Prime] (v : FinitePlacesAbove K (rationalPrimePlace p))
  {Dat : HarrisKottwitzPrimeLocalDatum D C p}
  {P : Prerequisites.{0}} {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
  {h : RationalProfiniteIntegerAdeleComparison}
  {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
  {Kcoeff : Type} [Field Kcoeff] [NumberField Kcoeff]
  {Vcoeff : Type} [AddCommGroup Vcoeff] [Module Kcoeff Vcoeff] [Module.Finite Kcoeff Vcoeff]
  (ρ : (D.rationalInvolution.baseChange Kcoeff).AlgebraicRepresentation Vcoeff)
  (ℓ : PrimeToFinitePlace p) (lam : FinitePlacesAbove Kcoeff ℓ.1)
  {U : TameLevel D p} (RU : IntegralRepresentation Dat P hAway compatibility U)
  (L : PointCountLevelCoefficients D (F₀ := F₀) (C := C) (Dat := Dat) v ρ ℓ lam RU)
  (g : D.rationalInvolution.PrimeToPoints p)
local notation "g₀" => MulOpposite.op g⁻¹
variable (RW : IntegralRepresentation Dat P hAway compatibility (CompactOpenLevel.heckeLevel U U (MulOpposite.op g⁻¹)))
  (M : PointCountHeckeCoefficients D v ρ ℓ lam RU L (MulOpposite.op g⁻¹) RW)
local notation "a₀" => CompactOpenLevel.heckeLeft U U g₀
local notation "b₀" => CompactOpenLevel.heckeRight U U g₀
local notation "a" => traitLevelMap v (RW.levelMap (a₀) RU)
local notation "b" => traitLevelMap v (RW.levelMap (b₀) RU)
variable {D v ρ ℓ lam RU L g RW}

include M in
/-- Finite fixed points of the integral Hecke correspondence at small level. -/
theorem PointCountHeckeCoefficients.finite_fixedPoints
    (hU : TameLevelSufficientlySmall D p U) {m : ℕ} (hm : 0 < m) :
    Finite (traitCorrespondenceFixedPoints v a b m) := by
  have hrep := integralRepresentabilityExistence Dat P hAway compatibility
  obtain ⟨hs, hl, hq⟩ := (hrep U hU).2 RU
  obtain ⟨hs', hl', hq'⟩ := (hrep (CompactOpenLevel.heckeLevel U U g₀) (hU.mono (fun _ hx => hx.1))).2 RW
  let : IsSeparated (traitModel v RU.scheme).hom := inferInstanceAs
    (IsSeparated (pullback.snd RU.structureMap (traitToPrimeLocal v)))
  let : LocallyOfFiniteType (traitModel v RU.scheme).hom := inferInstanceAs
    (LocallyOfFiniteType (pullback.snd RU.structureMap (traitToPrimeLocal v)))
  let : QuasiCompact (traitModel v RU.scheme).hom := inferInstanceAs
    (QuasiCompact (pullback.snd RU.structureMap (traitToPrimeLocal v)))
  let : IsSeparated (traitModel v RW.scheme).hom := inferInstanceAs
    (IsSeparated (pullback.snd RW.structureMap (traitToPrimeLocal v)))
  let : LocallyOfFiniteType (traitModel v RW.scheme).hom := inferInstanceAs
    (LocallyOfFiniteType (pullback.snd RW.structureMap (traitToPrimeLocal v)))
  let : QuasiCompact (traitModel v RW.scheme).hom := inferInstanceAs
    (QuasiCompact (pullback.snd RW.structureMap (traitToPrimeLocal v)))
  let : Etale (a).left := M.leftEtale
  exact finite_traitCorrespondenceFixedPoints v a b hm

end Langlands.Shimura.PEL.KottwitzPointCount
