import Langlands.Endoscopy.SU21.Induction
import Langlands.LocalFactor.NonabelianSystemExistsProof
import Langlands.ClassFieldTheory.Local.CommonClosureExistenceProof
import Langlands.LocalFactor.CommonClosureSpectralGenerationReduction
import Langlands.LocalFactor.CommonClosureCoherence
import Langlands.LocalFactor.CommonClosureRankOneEpsilon
import Langlands.LocalFactor.Abelian.NormalizedTwist
import Langlands.LocalFactor.DeligneHenniartVirtualReduction

/-!
# Induction of rank-one local constants and the tower law

Proof of `Langlands.Endoscopy.SU21.InductionStatement`. A common-closure
local-constant system exists by normalized reciprocity and the existence theorem
for systems. For a system, the induction law in degree zero is applied to a class
minus a multiple of the central twist of the trivial line, which expresses
induction of any class through the central ratio `towerLambda`. The rank-one value
is the abelian spectral epsilon expression, and transitivity of induction and of
the trace character gives the tower law.
-/

noncomputable section

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureSpectral Langlands.LocalFactor.NonabelianSystem
open Langlands.VirtualRepresentation

namespace Langlands.Endoscopy.SU21

universe u

namespace MonomialInduction

variable {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p)

/-- A common-closure local-constant system exists, with a normalized reciprocity
family chosen from the existence theorem of local class field theory. -/
theorem exists_isSystem :
    ∃ (e : ReciprocityFamily K) (ε : Assignment.{u,u} K), IsSystem K e ε := by
  obtain ⟨e, he⟩ :=
    LocalClassField.commonClosureReciprocityExistence.{u} p K K.canonicalTopologicalData
  obtain ⟨ε, hε⟩ := NonabelianSystem.exists_system.{u, u} K e he
  exact ⟨e, ε, hε⟩

variable {K}

/-- An additive assignment takes an integer multiple to the same power. -/
theorem value_zsmul {ε : Assignment.{u,u} K} (hε : AdditiveRelation K ε)
    (E : Extension K) (ψ : AdditiveCharacter K E) (μ : HaarMeasure K E)
    (n : ℤ) (x : Virtual.{u,u} K E) :
    ε E ψ μ (n • x) = ε E ψ μ x ^ n := by
  have h := map_zsmul (valueAddHom K ε hε E ψ μ) n x
  exact congrArg Additive.toMul h

/-- The trivial line has dimension one. -/
theorem degree_trivialLine (e : ReciprocityFamily K) (E : Extension K) :
    degree K E (trivialLine K e E) = 1 := by
  unfold trivialLine
  exact degree_characterClass K e E _

/-- The index of the smaller Weil subgroup in the larger one is the field degree. -/
theorem relIndex_weilSubgroup (E A : Extension K) (i : E.field ≤ A.field) :
    letI : Algebra E.field A.field := (IntermediateField.inclusion i).toAlgebra
    ((weilSubgroup K A).subgroupOf (weilSubgroup K E)).index =
      Module.finrank E.field A.field := by
  let : Algebra E.field A.field := (IntermediateField.inclusion i).toAlgebra
  let : IsScalarTower K.Carrier E.field A.field := IsScalarTower.of_algebraMap_eq' rfl
  have hA := DeligneHenniart.weilSubgroup_index K A
  have hE := DeligneHenniart.weilSubgroup_index K E
  have hrel : (weilSubgroup K A).relIndex (weilSubgroup K E) * (weilSubgroup K E).index =
      (weilSubgroup K A).index :=
    Subgroup.relIndex_mul_index (weilSubgroup_antitone K E A i)
  have htower := Module.finrank_mul_finrank K.Carrier E.field A.field
  have hpos : 0 < Module.finrank K.Carrier E.field := Module.finrank_pos
  change (weilSubgroup K A).relIndex (weilSubgroup K E) = _
  rw [hA, hE, ← htower, mul_comm] at hrel
  exact Nat.eq_of_mul_eq_mul_left hpos hrel

variable {e : ReciprocityFamily K} {ε : Assignment.{u,u} K}

/-- The central twist of the trivial line has dimension one. -/
theorem degree_centralTrivial (E : Extension K) :
    degree K E (virtualTwist K E (1 / 2) (trivialLine K e E)) = 1 := by
  rw [degree_virtualTwist, degree_trivialLine]

/-- Induction of an arbitrary class: the degree-zero part is moved upstairs and
the remaining multiple of the central trivial twist contributes a power of the
central ratio. -/
theorem value_induce (hε : IsSystem K e ε) (F E : Extension K) (h : F.field ≤ E.field)
    (ψ : AdditiveCharacter K F) (dx : HaarMeasure K F) (dz : HaarMeasure K E)
    (x : Virtual.{u,u} K E) :
    (ε F ψ dx (induce K F E h x) : ℂ) =
      (ε E (traceCharacter K F E h ψ) dz x : ℂ) *
        towerLambda K e ε F E h ψ dx dz ^ degree K E x := by
  set y := virtualTwist K E (1 / 2) (trivialLine K e E) with hy
  set d := degree K E x with hd
  let w : DegreeZero.{u, u} K E :=
    ⟨x - d • y, by
      change degree K E (x - d • y) = 0
      rw [map_sub, map_zsmul, degree_centralTrivial, ← hd, smul_eq_mul, mul_one, sub_self]⟩
  have hsplit : x = w.val + d • y := by
    change x = (x - d • y) + d • y
    rw [sub_add_cancel]
  have hindy :
      induce K F E h y = virtualTwist K F (1 / 2) (induce K F E h (trivialLine K e E)) :=
    (CommonClosureSpectralAnalytic.virtualTwist_induce K F E h (1 / 2) _).symm
  have hunits : ε F ψ dx (induce K F E h x) =
      ε E (traceCharacter K F E h ψ) dz x *
        (ε F ψ dx (induce K F E h y) * (ε E (traceCharacter K F E h ψ) dz y)⁻¹) ^ d := by
    conv_lhs => rw [hsplit, map_add, hε.2.1, hε.2.2.2.1 F E h ψ dx dz w, map_zsmul,
      value_zsmul hε.2.1]
    change ε E (traceCharacter K F E h ψ) dz (x - d • y) * _ = _
    rw [sub_eq_add_neg, hε.2.1, value_neg hε.2.1, value_zsmul hε.2.1, mul_zpow, inv_zpow]
    ac_rfl
  rw [hunits, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_inv_eq_inv_val,
    hindy]
  rfl

/-- The spectral twist of a rank-one class is the abelian spectral epsilon
expression of the field character upstairs. -/
theorem value_twist_characterClass (hε : IsSystem K e ε) (E : Extension K)
    (ψ : AdditiveCharacter K E) (μ : HaarMeasure K E) (χ : FieldCharacter K E) (s : ℂ) :
    letI := (fieldData K E).topology
    letI : MeasurableSpace E.field := borel E.field
    (ε E ψ μ (virtualTwist K E s (characterClass K e E χ)) : ℂ) =
      PadicAbelian.epsilon (fieldData K E) χ ψ μ.measure s := by
  let := (fieldData K E).topology
  let : MeasurableSpace E.field := borel E.field
  have h1 := conditionalDeligneValue_characterClass K e ε hε E ψ μ (weilCharacter K e E χ) s
  rw [conditionalDeligneValue] at h1
  change (ε E ψ μ (virtualTwist K E s
    (ExactGrothendieckGroup.characterClass (weilCharacter K e E χ))) : ℂ) = _
  rw [h1]
  have hchar : CommonClosureSpectralAnalytic.fieldCharacterEquiv K e E
      (character K E s * weilCharacter K e E χ) =
        (fieldData K E).normalizedAbsPowerCharacter s * χ := by
    apply ContinuousMonoidHom.ext
    intro u
    apply Units.ext
    have hu := CommonClosureSpectralAnalytic.fieldCharacterEquiv_isAbsTwist K e E hε.1
      (weilCharacter K e E χ) s u
    rw [hu, fieldCharacterEquiv_weilCharacter, ContinuousMonoidHom.mul_apply, Units.val_mul,
      PadicField.TopologicalData.normalizedAbsPowerCharacter_apply, mul_comm]
  rw [hchar]
  exact PadicAbelian.abelianEpsilonExpression_normalizedAbsPower_mul (fieldData K E) χ ψ μ s

end MonomialInduction

open MonomialInduction in
/-- **AGIKMS §1.7 and §2.6: induction of a rank-one local factor.** A
common-closure local-constant system exists. For every such system, the central
ratio `towerLambda` is nonzero, the monomial gamma expression of an induced
character is that ratio times the Tate gamma expression upstairs, and the central
ratios satisfy the tower law `l(A/F) = l(A/E) l(E/F)^[A:E]`. -/
theorem inductionStatement {p : ℕ} [Fact p.Prime] (K : PadicField.{u} p) :
    InductionStatement K := by
  refine ⟨exists_isSystem K, ?_⟩
  intro e ε hε F E h ψ dx dz
  dsimp only
  refine ⟨div_ne_zero (Units.ne_zero _) (Units.ne_zero _), ?_, ?_⟩
  · intro χ s
    dsimp only [inducedGamma, TateRecovery.tateGamma,
      Langlands.Endoscopy.LocalFactor.ordinaryGamma]
    rw [CommonClosureSpectralAnalytic.virtualTwist_induce, value_induce hε F E h ψ dx dz,
      degree_virtualTwist, degree_characterClass, zpow_one, value_twist_characterClass hε]
    ring
  · intro A i da
    have hdeg : degree K E (virtualTwist K E (1 / 2) (induce K E A i (trivialLine K e A))) =
        ((letI : Algebra E.field A.field := (IntermediateField.inclusion i).toAlgebra
          Module.finrank E.field A.field : ℕ) : ℤ) := by
      rw [degree_virtualTwist, degree_induce, degree_trivialLine, mul_one,
        relIndex_weilSubgroup E A i]
    have hL : towerLambda K e ε F A (h.trans i) ψ dx da =
        (ε F ψ dx (virtualTwist K F (1 / 2)
          (induce K F A (h.trans i) (trivialLine K e A))) : ℂ) /
        (ε A (traceCharacter K F A (h.trans i) ψ) da
          (virtualTwist K A (1 / 2) (trivialLine K e A)) : ℂ) := rfl
    have hR : towerLambda K e ε E A i (traceCharacter K F E h ψ) dz da =
        (ε E (traceCharacter K F E h ψ) dz (virtualTwist K E (1 / 2)
          (induce K E A i (trivialLine K e A))) : ℂ) /
        (ε A (traceCharacter K E A i (traceCharacter K F E h ψ)) da
          (virtualTwist K A (1 / 2) (trivialLine K e A)) : ℂ) := rfl
    rw [hL, hR, ← induce_trans K F E A h i, CommonClosureSpectralAnalytic.virtualTwist_induce,
      value_induce hε F E h ψ dx dz, hdeg, zpow_natCast, traceCharacter_trans K F E A h i ψ]
    ring

end Langlands.Endoscopy.SU21
