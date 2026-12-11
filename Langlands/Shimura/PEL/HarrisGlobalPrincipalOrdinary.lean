import Langlands.Shimura.PEL.HarrisGlobalLocalCompatibility
import Langlands.Shimura.PEL.HarrisGlobalFrameLift
import Langlands.Shimura.PEL.HarrisGlobalModuliPoints
import Langlands.Shimura.PEL.HarrisKottwitzPrimeLocalPrincipalComparison
import Langlands.AbelianScheme.Tate.AwayPlaceCoordinates

/-! # Global moduli conditions over a prime-local base as principal ordinary data -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Shimura.PEL Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates
open Langlands.PrimeLocalIntegers
open Langlands.GroupScheme.Tate (Index)
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)
open HarrisKottwitzPrimeLocalTuple

section Reference

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)

/-- The integral lattice of the Harris PEL datum, as reference lattice of a prime-local datum
whose integer order lies in the Harris order. -/
@[reducible]
def harrisReferenceLattice (h : Dat.integerOrder ≤ D.harrisHodgePELIntegralOrder C) :
    Dat.ReferenceLattice where
  lattice := D.harrisHodgePELIntegralLattice C
  isLattice := inferInstance
  integerOrder_le _ ha _ hx := D.harrisHodgePELIntegralOrder_mul_mem_integralLattice C (h ha) hx
  isInteger x y := D.harrisHodgePELIntegralLattice_isInteger C x y

end Reference

section Comparison

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] (Dat : HarrisKottwitzPrimeLocalDatum D C p)
    (hOrder : Dat.order.toSubmodule =
      Submodule.span (PrimeLocalIntegers p) (D.harrisHodgePELIntegralOrder C : Set A))
    {T₀ : Finset (Global.FinitePlace K)} (hp : p ∉ primesBelow K T₀)
    (f : MvPolynomial (D.IntegralBasisIndex C) ((T₀ : Set (Global.FinitePlace K)).integer K))
    (hf : MvPolynomial.map ((T₀ : Set (Global.FinitePlace K)).integer K).toSubring.subtype f =
      D.integralBasisReflexDeterminant C)

local notation "𝔒" => D.harrisHodgePELIntegralOrder C
local notation "g" => (Module.finrank ℚ E * n ^ 2)

/-- The reference lattice of `withIntegralBasis`: the integral lattice of the Harris PEL
datum. -/
@[reducible]
def withIntegralBasisReferenceLattice :
    (Dat.withIntegralBasis hOrder hp f hf).ReferenceLattice :=
  (Dat.withIntegralBasis hOrder hp f hf).harrisReferenceLattice
    (Dat.integerOrder_withIntegralBasis hOrder hp f hf).le

attribute [local instance] withIntegralBasisReferenceLattice

theorem referenceLattice_withIntegralBasis :
    (Dat.withIntegralBasis hOrder hp f hf).referenceLattice = D.harrisHodgePELIntegralLattice C :=
  rfl

/-- An action of the Harris order, transported to the integer order of `withIntegralBasis` and
back, is unchanged. -/
theorem comp_integerOrderEquivHarris_comp_symm {B : Type*} [Ring B] (α : 𝔒 →+* B) :
    (α.comp (Dat.integerOrderEquivHarris hOrder hp f hf).toRingEquiv.toRingHom).comp
      (Dat.integerOrderEquivHarris hOrder hp f hf).symm.toRingEquiv.toRingHom = α := by
  ext x
  simp

/-- An action of the integer order of `withIntegralBasis`, transported to the Harris order and
back, is unchanged. -/
theorem comp_integerOrderEquivHarris_symm_comp {B : Type*} [Ring B]
    (i : (Dat.withIntegralBasis hOrder hp f hf).integerOrder →+* B) :
    (i.comp (Dat.integerOrderEquivHarris hOrder hp f hf).symm.toRingEquiv.toRingHom).comp
      (Dat.integerOrderEquivHarris hOrder hp f hf).toRingEquiv.toRingHom = i := by
  ext x
  simp

variable (P : Prerequisites.{0}) {S : Scheme.{0}} [IsLocallyNoetherian S]
    (s : S ⟶ Spec (CommRingCat.of (PrimeLocalRingOfIntegers K p)))

/-- The rational action of the localization at `p` of a datum with a compatible action of the
integer order of `withIntegralBasis` is the rational Harris action of the corresponding action of
the Harris order. -/
theorem rationalAction_tupleOfOrdinary_withIntegralBasis {d m : ℕ} (X : Datum P S g d m)
    (hdp : d.Coprime p)
    (i : (Dat.withIntegralBasis hOrder hp f hf).integerOrder →+* CategoryTheory.End X.abelian)
    (hi : (Dat.withIntegralBasis hOrder hp f hf).CompatibleIntegerOrderAction s P
      X.dualWitness X.polarization i) :
    ((Dat.withIntegralBasis hOrder hp f hf).tupleOfOrdinary (s := s) X hdp i hi).rationalAction =
      D.harrisHodgePELRationalAction C X.abelian
        (i.comp (Dat.integerOrderEquivHarris hOrder hp f hf).symm.toRingEquiv.toRingHom) := by
  refine (D.harrisHodgePELRationalAction_unique C X.abelian _ _ fun x => ?_).symm
  have hx : (x : A) = ((Dat.withIntegralBasis hOrder hp f hf).integerOrderInclusion
      ((Dat.integerOrderEquivHarris hOrder hp f hf).symm x) : A) :=
    (Dat.coe_integerOrderEquivHarris_symm hOrder hp f hf x).symm
  rw [hx]
  refine (HarrisKottwitzPrimeLocalTuple.rationalAction_order
    (X := (Dat.withIntegralBasis hOrder hp f hf).tupleOfOrdinary (s := s) X hdp i hi) _).trans ?_
  change endPToEnd0 p X.abelian ((Dat.withIntegralBasis hOrder hp f hf).localizedIntegerOrderAction
    X.abelian i _) = _
  rw [localizedIntegerOrderAction_apply_inclusion, endPToEnd0_endToEndP]
  have he : (i.comp (Dat.integerOrderEquivHarris hOrder hp f hf).symm.toRingEquiv.toRingHom) x =
      i ((Dat.integerOrderEquivHarris hOrder hp f hf).symm x) := by
    simp
  rw [he]
  rfl

variable {h : Global.RationalProfiniteIntegerAdeleComparison}
    (hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p)
    (compatibility : RelativeFiniteWeilTransitionStatement.{0})

/-- **From the global moduli conditions to prime-local lifts.** Let `X` be a polarized datum of
degree `d²` with `d > 0` and full level `ℓ₀ ^ N` over a locally Noetherian quasi-separated scheme
over `𝒪_K ⊗ ℤ_(p)`, where `ℓ₀` is the prime below a retained place `v₀`. Suppose that `d` is
prime to `p` and a normalized degree index of `withIntegralBasis`, and that every prime outside
`T'` is an auxiliary frame prime not dividing `d`. If an action `α` of the Harris order on `X`
satisfies the conditions of the global moduli problem for the integral Harris lattice and its
reference basis `b`, then the corresponding action of the integer order of `withIntegralBasis`
satisfies the prime-local compatibility conditions, and its localized tuple lifts the full level
of `X` integrally at every geometric point. -/
theorem exists_hasIntegralFullLevelLift_of_globalModuliCondition [QuasiSeparatedSpace S]
    {d : ℕ} (hd : 0 < d) (hdp : d.Coprime p)
    (hidx : (Dat.withIntegralBasis hOrder hp f hf).IsNormalizedDegreeIndex P hAway compatibility d)
    (v₀ : PrimeToFinitePlace p) (N : ℕ) (T' : Finset Nat.Primes)
    (hT' : ∀ ℓ : Nat.Primes, ℓ ∉ T' → IsAuxiliaryFramePrime D C ℓ ∧ ¬ (ℓ : ℕ) ∣ d)
    (b : Fin (2 * g) → A)
    (hb : b = fun i => (Module.finBasis ℤ (Dat.withIntegralBasis hOrder hp f hf).referenceLattice
      ((finCongr (Dat.withIntegralBasis hOrder hp f hf).referenceLattice_finrank).symm i) : A))
    (X : Datum P S g d ((placePrime p v₀ : ℕ) ^ N)) (α : 𝔒 →+* CategoryTheory.End X.abelian)
    (hα : D.GlobalModuliCondition C f P (placePrime p v₀ : ℕ) N compatibility
      (D.harrisHodgePELIntegralLattice C) T' b
      (s ≫ Spec.map (CommRingCat.ofHom (integerToPrimeLocal K T₀ p hp))) X α) :
    ∃ hi : (Dat.withIntegralBasis hOrder hp f hf).CompatibleIntegerOrderAction s P
        X.dualWitness X.polarization
        (α.comp (Dat.integerOrderEquivHarris hOrder hp f hf).toRingEquiv.toRingHom),
      ∀ a : HarrisGeometricPoint S,
        ((Dat.withIntegralBasis hOrder hp f hf).tupleOfOrdinary (s := s) X hdp _
          hi).HasIntegralFullLevelLift hAway compatibility
          ⟨(placePrime p v₀ : ℕ) ^ N, pow_pos (placePrime p v₀).prop.pos N,
            (coprime_placePrime p v₀).pow_left N⟩ X.level a := by
  let e := Dat.integerOrderEquivHarris hOrder hp f hf
  have hc := (Dat.compatibleIntegerOrderAction_withIntegralBasis_iff hOrder hp f hf s P
    X.dualWitness X.polarization α).2 hα.1
  refine ⟨hc, fun a => ?_⟩
  have : FiniteDimensional ℚ A := by
    have : Module.Finite E A := Module.Finite.of_basis D.totallyRealBasis
    exact FiniteDimensional.trans ℚ E A
  have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := K) (by
    rw [D.dimension]
    exact pow_pos (Nat.zero_lt_of_lt D.rank_gt_one) _)
  have hrat := Dat.rationalAction_tupleOfOrdinary_withIntegralBasis hOrder hp f hf P s X hdp
    _ hc
  have hcomp : (α.comp e.toRingEquiv.toRingHom).comp e.symm.toRingEquiv.toRingHom = α :=
    Dat.comp_integerOrderEquivHarris_comp_symm hOrder hp f hf α
  rw [hcomp] at hrat
  subst hb
  refine hasIntegralFullLevelLift_of_hasIntegralPrimeFrame_at
    (Dat := Dat.withIntegralBasis hOrder hp f hf)
    (X := (Dat.withIntegralBasis hOrder hp f hf).tupleOfOrdinary (s := s) X hdp _ hc)
    (pol := X.polarization) rfl X.polarized hd X.degree hidx ?_ a ?_ v₀ N X.level ?_
  · intro x hx y hy
    obtain ⟨z, hz⟩ := D.harrisHodgePELIntegralLattice_isInteger C ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨z, hz⟩
  · intro v
    rw [hrat]
    have hunit : IsUnit (((placePrime p v : Nat.Primes) : ℕ) : Γ(S, ⊤)) := by
      simpa using placePrime_pow_isUnit s v 1
    exact D.hasIntegralPrimeFrame_of_forall_mem C P X α hα.1.1 compatibility T' hα.2.1
      hT' (placePrime p v) hunit a
  · rw [hrat]
    exact hα.2.2 a

/-- **From prime-local lifts to the global moduli conditions.** Let `X` be a polarized datum of
degree `d²` and full level `ℓ₀ ^ N` over a locally Noetherian quasi-separated scheme over
`𝒪_K ⊗ ℤ_(p)`, where `ℓ₀` is the prime below a retained place `v₀`, with `d` prime to `p`, and let
the primes of `T'` be prime to `p`. If an action `i` of the integer order of `withIntegralBasis`
on `X` satisfies the prime-local compatibility conditions and its localized tuple lifts the full
level of `X` integrally at every geometric point, then the corresponding action of the Harris
order satisfies the conditions of the global moduli problem for the integral Harris lattice and
its reference basis `b`. -/
theorem globalModuliCondition_of_hasIntegralFullLevelLift [QuasiSeparatedSpace S]
    {d : ℕ} (hdp : d.Coprime p) (v₀ : PrimeToFinitePlace p) (N : ℕ) (T' : Finset Nat.Primes)
    (hT'p : ∀ ℓ ∈ T', (ℓ : ℕ).Coprime p)
    (b : Fin (2 * g) → A)
    (hb : b = fun i => (Module.finBasis ℤ (Dat.withIntegralBasis hOrder hp f hf).referenceLattice
      ((finCongr (Dat.withIntegralBasis hOrder hp f hf).referenceLattice_finrank).symm i) : A))
    (X : Datum P S g d ((placePrime p v₀ : ℕ) ^ N))
    (i : (Dat.withIntegralBasis hOrder hp f hf).integerOrder →+* CategoryTheory.End X.abelian)
    (hi : (Dat.withIntegralBasis hOrder hp f hf).CompatibleIntegerOrderAction s P
      X.dualWitness X.polarization i)
    (hlift : ∀ a : HarrisGeometricPoint S,
      ((Dat.withIntegralBasis hOrder hp f hf).tupleOfOrdinary (s := s) X hdp i
        hi).HasIntegralFullLevelLift hAway compatibility
        ⟨(placePrime p v₀ : ℕ) ^ N, pow_pos (placePrime p v₀).prop.pos N,
          (coprime_placePrime p v₀).pow_left N⟩ X.level a) :
    D.GlobalModuliCondition C f P (placePrime p v₀ : ℕ) N compatibility
      (D.harrisHodgePELIntegralLattice C) T' b
      (s ≫ Spec.map (CommRingCat.ofHom (integerToPrimeLocal K T₀ p hp))) X
      (i.comp (Dat.integerOrderEquivHarris hOrder hp f hf).symm.toRingEquiv.toRingHom) := by
  let e := Dat.integerOrderEquivHarris hOrder hp f hf
  have hcomp : (i.comp e.symm.toRingEquiv.toRingHom).comp e.toRingEquiv.toRingHom = i :=
    Dat.comp_integerOrderEquivHarris_symm_comp hOrder hp f hf i
  have hc : (Dat.withIntegralBasis hOrder hp f hf).CompatibleIntegerOrderAction s P
      X.dualWitness X.polarization
      ((i.comp e.symm.toRingEquiv.toRingHom).comp e.toRingEquiv.toRingHom) := by
    rw [hcomp]
    exact hi
  have hrat := Dat.rationalAction_tupleOfOrdinary_withIntegralBasis hOrder hp f hf P s X hdp i hi
  refine ⟨(Dat.compatibleIntegerOrderAction_withIntegralBasis_iff hOrder hp f hf s P
    X.dualWitness X.polarization _).1 hc, ?_, ?_⟩
  · intro ℓ hℓ a
    obtain ⟨v, rfl⟩ : ∃ v, placePrime p v = ℓ :=
      ⟨(placeAwayPrimeEquiv p).symm ⟨ℓ, hT'p ℓ hℓ⟩,
        congrArg Subtype.val ((placeAwayPrimeEquiv p).apply_symm_apply ⟨ℓ, hT'p ℓ hℓ⟩)⟩
    obtain ⟨η, hη⟩ := hlift a
    have hframe := η.hasIntegralPrimeFrame (pol := X.polarization) hη.1 rfl v
    rw [hrat] at hframe
    exact hframe
  · intro a
    obtain ⟨η, hη⟩ := hlift a
    have hred := η.hasIntegralPrimeFrameReducingTo (pol := X.polarization) rfl v₀ N X.level hη
    rw [hrat] at hred
    subst hb
    exact hred

/-- **Global moduli conditions over a prime-local base.** Under the hypotheses of
`exists_hasIntegralFullLevelLift_of_globalModuliCondition`, together with the condition that the
primes of `T'` are prime to `p`, the actions of the Harris order on `X` satisfying the conditions
of the global moduli problem for the integral Harris lattice and its reference basis correspond,
through `integerOrderEquivHarris`, to the actions of the integer order of `withIntegralBasis`
satisfying the prime-local compatibility conditions whose localized tuple lifts the full level of
`X` integrally at every geometric point. -/
def globalModuliConditionEquiv [QuasiSeparatedSpace S] {d : ℕ} (hd : 0 < d)
    (hdp : d.Coprime p)
    (hidx : (Dat.withIntegralBasis hOrder hp f hf).IsNormalizedDegreeIndex P hAway compatibility d)
    (v₀ : PrimeToFinitePlace p) (N : ℕ) (T' : Finset Nat.Primes)
    (hT'p : ∀ ℓ ∈ T', (ℓ : ℕ).Coprime p)
    (hT' : ∀ ℓ : Nat.Primes, ℓ ∉ T' → IsAuxiliaryFramePrime D C ℓ ∧ ¬ (ℓ : ℕ) ∣ d)
    (b : Fin (2 * g) → A)
    (hb : b = fun i => (Module.finBasis ℤ (Dat.withIntegralBasis hOrder hp f hf).referenceLattice
      ((finCongr (Dat.withIntegralBasis hOrder hp f hf).referenceLattice_finrank).symm i) : A))
    (X : Datum P S g d ((placePrime p v₀ : ℕ) ^ N)) :
    {α : 𝔒 →+* CategoryTheory.End X.abelian //
      D.GlobalModuliCondition C f P (placePrime p v₀ : ℕ) N compatibility
        (D.harrisHodgePELIntegralLattice C) T' b
        (s ≫ Spec.map (CommRingCat.ofHom (integerToPrimeLocal K T₀ p hp))) X α} ≃
    {i : (Dat.withIntegralBasis hOrder hp f hf).integerOrder →+* CategoryTheory.End X.abelian //
      ∃ hi : (Dat.withIntegralBasis hOrder hp f hf).CompatibleIntegerOrderAction s P
          X.dualWitness X.polarization i,
        ∀ a : HarrisGeometricPoint S,
          ((Dat.withIntegralBasis hOrder hp f hf).tupleOfOrdinary (s := s) X hdp i
            hi).HasIntegralFullLevelLift hAway compatibility
            ⟨(placePrime p v₀ : ℕ) ^ N, pow_pos (placePrime p v₀).prop.pos N,
              (coprime_placePrime p v₀).pow_left N⟩ X.level a} where
  toFun α := ⟨α.1.comp (Dat.integerOrderEquivHarris hOrder hp f hf).toRingEquiv.toRingHom,
    Dat.exists_hasIntegralFullLevelLift_of_globalModuliCondition hOrder hp f hf P s hAway
      compatibility hd hdp hidx v₀ N T' hT' b hb X α.1 α.2⟩
  invFun i := ⟨i.1.comp (Dat.integerOrderEquivHarris hOrder hp f hf).symm.toRingEquiv.toRingHom,
    i.2.elim fun hi hlift => Dat.globalModuliCondition_of_hasIntegralFullLevelLift hOrder hp f hf
      P s hAway compatibility hdp v₀ N T' hT'p b hb X i.1 hi hlift⟩
  left_inv α := Subtype.ext (Dat.comp_integerOrderEquivHarris_comp_symm hOrder hp f hf α.1)
  right_inv i := Subtype.ext (Dat.comp_integerOrderEquivHarris_symm_comp hOrder hp f hf i.1)

end Comparison

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalDatum
