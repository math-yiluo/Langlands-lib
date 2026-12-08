import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalTrait
import Langlands.Shimura.Unitary.KottwitzChart

/-! # The place trait with the conjugated Harris base map -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain
open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open Langlands.GaloisRepresentation
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
open Langlands.Shimura.KottwitzUnramified (integerConjugation)

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {E F : Type} [Field E] [IsTotallyReal E]
variable [Field F] [NumberField F] [IsTotallyComplex F]
variable [Algebra E F] [Algebra.IsQuadraticExtension E F]
variable (p : ℕ) [Fact p.Prime]

local notation "S" => Algebra.algebraMapSubmonoid (𝓞 F) (Ideal.span {(p : ℤ)}).primeCompl
local notation "B" => PrimeLocalRingOfIntegers F p

variable (E F) in
/-- The CM involution on the ring of integers localized away from the rational prime. -/
def cmPrimeLocalConjugation : B →+* B :=
  IsLocalization.lift (M := S)
    (g := (algebraMap (𝓞 F) B).comp (integerConjugation E F).toRingHom) (by
      rintro ⟨_, z, hz, rfl⟩
      have h : integerConjugation E F (algebraMap ℤ (𝓞 F) z) =
          algebraMap ℤ (𝓞 F) z := by rw [eq_intCast, map_intCast]
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom, h]
      exact IsLocalization.map_units B
        (⟨algebraMap ℤ (𝓞 F) z, z, hz, rfl⟩ : S))

variable (E F) in
/-- The conjugation map on the prime-local base used by the integral moduli problem. -/
def cmPrimeLocalConjugationMap : Spec (.of B) ⟶ Spec (.of B) :=
  Spec.map (CommRingCat.ofHom (cmPrimeLocalConjugation E F p))

variable (E F) in
@[reassoc]
theorem primeLocalGenericMap_conjugation :
    primeLocalGenericMap F p ≫ cmPrimeLocalConjugationMap E F p =
      cmConjugationBaseMap E F ≫ primeLocalGenericMap F p := by
  rw [primeLocalGenericMap, cmPrimeLocalConjugationMap, cmConjugationBaseMap,
    ← Spec.map_comp, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply IsLocalization.ringHom_ext S
  ext x
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply,
    cmPrimeLocalConjugation, primeLocalRingOfIntegersToField, IsLocalization.lift_eq]
  rfl

variable (v : Langlands.Global.FinitePlace F) [v.asIdeal.LiesOver (rationalPrimePlace p).asIdeal]

local notation "O" => CMIntegralTraitRing v

/-- The place trait over the prime-local base, with the complex conjugation that
relates the determinant conventions of the integral and rational problems. -/
def cmConjugateTraitPoint : Spec (.of O) ⟶ Spec (.of B) :=
  cmPrimeLocalTraitPoint p v ≫ cmPrimeLocalConjugationMap E F p

@[reassoc]
theorem cmConjugateTraitPoint_generic :
    cmIntegralTraitGenericMap v ≫ cmConjugateTraitPoint (E := E) p v =
      cmConjugationBaseMap E F ≫ primeLocalGenericMap F p := by
  rw [cmConjugateTraitPoint, cmPrimeLocalTraitPoint_generic_assoc, primeLocalGenericMap_conjugation]

/-- The trait base change for the normalized rational Harris reflex map. -/
def cmConjugateTraitBaseChange : Over (Spec (.of B)) ⥤ Over (Spec (.of O)) :=
  Over.pullback (cmConjugateTraitPoint (E := E) p v)

/-- Its generic fibre is the prime-local generic fibre pulled back by CM conjugation. -/
def cmConjugateTraitGenericIso :
    cmConjugateTraitBaseChange (E := E) p v ⋙ Over.pullback (cmIntegralTraitGenericMap v) ≅
      Over.pullback (primeLocalGenericMap F p) ⋙ Over.pullback (cmConjugationBaseMap E F) :=
  (Over.pullbackComp (cmIntegralTraitGenericMap v) (cmConjugateTraitPoint (E := E) p v)).symm ≪≫
    eqToIso (congrArg (fun g => Over.pullback g) (cmConjugateTraitPoint_generic (E := E) p v)) ≪≫
    Over.pullbackComp (cmConjugationBaseMap E F) (primeLocalGenericMap F p)

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
