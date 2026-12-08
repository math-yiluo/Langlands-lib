import Langlands.Galois.FinitePlaceResidueCharacteristic
import Langlands.Shimura.PEL.HarrisKottwitzGenericFibre
import Langlands.Shimura.PEL.HarrisTaylorCMTameIntegralTower

/-! # Restriction of the prime-local Harris models to a place trait -/

noncomputable section

namespace Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

open NumberField IsDedekindDomain
open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits
open Langlands.GaloisRepresentation
open Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {F : Type} [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
variable (v : Langlands.Global.FinitePlace F) [v.asIdeal.LiesOver (rationalPrimePlace p).asIdeal]

local notation "S" => Algebra.algebraMapSubmonoid (𝓞 F) (Ideal.span {(p : ℤ)}).primeCompl
local notation "O" => CMIntegralTraitRing v
local notation "B" => PrimeLocalRingOfIntegers F p

private theorem primeLocalSubmonoid_le_place :
    S ≤ v.asIdeal.primeCompl := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := hx
  change (algebraMap ℤ (𝓞 F) z) ∉ v.asIdeal
  intro h
  have hv : residueCharacteristic v = p :=
    (residueCharacteristic_eq_of_liesOver (rationalPrimePlace p) v).trans
      (residueCharacteristic_eq_of_natCast_mem Fact.out (natCast_mem_rationalPrimePlace p))
  let : CharP (𝓞 F ⧸ v.asIdeal) p := hv ▸ ringChar.charP _
  have hzero := (Ideal.Quotient.eq_zero_iff_mem).mpr h
  rw [eq_intCast, map_intCast] at hzero
  exact hz (Ideal.mem_span_singleton.mpr ((CharP.intCast_eq_zero_iff _ p z).mp hzero))

/-- Every inverted integer of the prime-local base is a unit on the place trait. -/
def cmPrimeLocalToTrait : B →+* O :=
  IsLocalization.lift (M := S) (g := algebraMap (𝓞 F) O)
    (fun x => IsLocalization.map_units O ⟨x.1, primeLocalSubmonoid_le_place p v x.2⟩)

theorem cmPrimeLocalToTrait_comp_toField :
    (algebraMap O F).comp (cmPrimeLocalToTrait p v) = primeLocalRingOfIntegersToField F p := by
  apply IsLocalization.ringHom_ext S
  ext x
  simp only [RingHom.comp_apply, cmPrimeLocalToTrait, primeLocalRingOfIntegersToField,
    IsLocalization.lift_eq]
  rfl

/-- The place trait of the CM field as a scheme over the prime-local base. -/
def cmPrimeLocalTraitPoint : Spec (.of O) ⟶ Spec (.of B) :=
  Spec.map (CommRingCat.ofHom (cmPrimeLocalToTrait p v))

/-- The generic point of the trait induces the specified prime-local
generic base change. -/
@[reassoc]
theorem cmPrimeLocalTraitPoint_generic :
    cmIntegralTraitGenericMap v ≫ cmPrimeLocalTraitPoint p v = primeLocalGenericMap F p := by
  rw [cmIntegralTraitGenericMap, cmPrimeLocalTraitPoint, ← Spec.map_comp]
  exact congrArg (fun t => Spec.map (CommRingCat.ofHom t)) (cmPrimeLocalToTrait_comp_toField p v)

/-- Restriction of a prime-local scheme and its morphisms to the place trait. -/
def cmPrimeLocalTraitBaseChange : Over (Spec (.of B)) ⥤ Over (Spec (.of O)) :=
  Over.pullback (cmPrimeLocalTraitPoint p v)

/-- The generic fibre of the restriction to the trait is naturally the
specified generic fibre of the prime-local scheme. -/
def cmPrimeLocalTraitGenericIso :
    cmPrimeLocalTraitBaseChange p v ⋙ Over.pullback (cmIntegralTraitGenericMap v) ≅
      Over.pullback (primeLocalGenericMap F p) :=
  (Over.pullbackComp (cmIntegralTraitGenericMap v) (cmPrimeLocalTraitPoint p v)).symm ≪≫
    eqToIso (congrArg (fun g => Over.pullback g) (cmPrimeLocalTraitPoint_generic p v))

end Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
