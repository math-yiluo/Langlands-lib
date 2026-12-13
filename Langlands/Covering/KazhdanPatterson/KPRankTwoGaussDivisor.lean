import Langlands.Covering.KazhdanPatterson.KPRankTwoGaussContinuationReduction
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningSimpleDivisorProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningFamilyLaws
import Langlands.Covering.KazhdanPatterson.KPIntertwiningDivisorPairingReduction
import Langlands.Covering.KazhdanPatterson.KPNormalizedIntertwiningHolomorphyProof
import Langlands.Covering.KazhdanPatterson.KPContinuedConstantTermKFiniteProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedConstantTermKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinHolomorphyKFiniteReduction
import Langlands.Covering.KazhdanPatterson.KPEisensteinConstantTermPrincipleKFiniteProof

set_option autoImplicit false

namespace Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData

open Langlands.Global KTheory KPRankTwoGaussExpansion
open Langlands.Covering.GenuineAutomorphic
open scoped Classical

attribute [local instance] trivialCoefficientAction

universe u

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} (C : KPRankTwoAdelicCoverData hζ)
  {ε : rootsOfUnity n K →* ℂˣ}

local notation "D" => C.datum

private theorem perm_rankTwo (w : Equiv.Perm (Fin 2)) {i j : Fin 2} (h : i < j) :
    w = 1 ∨ w = Equiv.swap i j := by
  have hw : w i ≠ w j := w.injective.ne h.ne
  by_cases hi : w i = i
  · left
    apply Equiv.ext
    intro k
    change w k = k
    rcases show k = i ∨ k = j by omega with rfl | rfl <;> omega
  · right
    apply Equiv.ext
    intro k
    rcases show k = i ∨ k = j by omega with rfl | rfl
    · rw [Equiv.swap_apply_left]
      omega
    · rw [Equiv.swap_apply_right]
      omega

set_option maxHeartbeats 1600000 in
/-- On the unique positive root divisor both Weyl operators fix the flat value. -/
theorem gaussDivisorIdentity (hε : Function.Injective ε) :
    letI := C.localTopology
    letI := C.localTopologicalGroup
    KPNormalizedIntertwiningDivisorProperties D 0 C.isOpen_liftedLevel
      C.isLocalHomeomorph_projection coefficient_pow C.rationalLift C.projection_rationalLift ε := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  intro μ hμ N hN ω l hω hl i j hij χ hχ w f hf F hF ν hν hdiv
  have hs := kpNormalizedIntertwiningSimpleDivisor K n hζ 2 0 C.hc C.ρ C.J C.hJ C.split
    C.split_right C.hcoeff torusQuotientProjection_injective C.isOpen_liftedLevel
    C.isLocalHomeomorph_projection ε hε μ hμ N hN ω l hω hl i j (by omega) χ hχ f hf F hF ν hν hdiv
  have hid := hN.one_flatValue hω hl (fun a b hab => by
    obtain rfl : a = i := by omega
    obtain rfl : b = j := by omega
    exact ⟨χ, hχ⟩) hf hF (ν := ν) hν
  have fix (v : Equiv.Perm (Fin 2)) : N v (F ν) = F ν := by
    rcases perm_rankTwo v hij with rfl | rfl
    · exact hid
    · exact hs
  exact (fix _).trans (fix _).symm

set_option maxHeartbeats 2400000 in
/-- Normalized holomorphy for the rank-two arithmetic cover with twisting parameter zero. -/
theorem gaussScalarHolomorphy [CompactSpace (AdeleQuotient K)] (hε : Function.Injective ε) :
    letI := C.localTopology
    letI := C.localTopologicalGroup
    KPEisensteinHolomorphyKFiniteProperties D 0 C.isOpen_liftedLevel
      C.isLocalHomeomorph_projection coefficient_pow C.rationalLift C.projection_rationalLift ε := by
  let _ := C.localTopology
  let _ := C.localTopologicalGroup
  have hroot : ∀ ω : kpPowerCenterPreimage D 0 →* ℂˣ, IsKPEisensteinCharacter D 0 C.rationalLift ε ω →
      ∀ i j : Fin 2, i < j → ∃ χ : HeckeCharacter K, IsKPRootPowerHeckeCharacter D 0 ω i j χ :=
    fun ω hω i j hij => kpWeil_exists_isKPRootPowerHeckeCharacter hζ 0 C.hc C.ρ C.hJ C.split
      C.split_right C.hcoeff C.isOpen_liftedLevel C.isLocalHomeomorph_projection C.rationalLift
      C.projection_rationalLift ε ω hω hij.ne
  refine kpEisensteinHolomorphyKFiniteProperties_of_normalizedConstantTerm D 0 C.isOpen_liftedLevel
    C.isLocalHomeomorph_projection coefficient_pow C.rationalLift C.projection_rationalLift ε
    kpEisensteinConstantTermPrincipleKFinite ?_ hroot
  refine kpNormalizedConstantTermHolomorphyKFiniteProperties_of_inputs D 0 C.isOpen_liftedLevel
    C.isLocalHomeomorph_projection coefficient_pow C.rationalLift C.projection_rationalLift ε
    heckeCompletedLFunctionPoles_proof
    (kpContinuedConstantTermKFinite K n hζ 2 0 C.hc C.ρ C.J C.hJ C.split C.split_right C.hcoeff
      torusQuotientProjection_injective C.isOpen_liftedLevel C.isLocalHomeomorph_projection ε hε)
    (kpNormalizedIntertwiningHolomorphyKFinite K n hζ 2 0 C.hc C.ρ C.J C.hJ C.split C.split_right
      C.hcoeff torusQuotientProjection_injective C.isOpen_liftedLevel C.isLocalHomeomorph_projection ε hε) ?_
  have hpair := kpIntertwiningDivisorPairingProperties_of_inputs D 0 C.isOpen_liftedLevel
    C.isLocalHomeomorph_projection coefficient_pow C.rationalLift C.projection_rationalLift ε
    heckeCompletedLFunctionPoles_proof
    (kpNormalizedIntertwiningCoefficient K n hζ 2 0 C.hc C.ρ C.J C.hJ C.split C.split_right C.hcoeff
      torusQuotientProjection_injective C.isOpen_liftedLevel C.isLocalHomeomorph_projection ε hε)
    (kpNormalizedCoefficientDivisorProperties_of_operators
      (kpNormalizedIntertwiningExistence K n hζ 2 0 C.hc C.ρ C.J C.hJ C.split C.split_right C.hcoeff
        torusQuotientProjection_injective C.isOpen_liftedLevel C.isLocalHomeomorph_projection ε hε)
      (C.gaussDivisorIdentity hε)) hroot (fun _ _ _ _ a b d hab hbd => by omega)
  intro μ hμ ω l hω hl i j hij χ hχ S w f hf
  exact hpair μ hμ ω l hω hl i j hij χ hχ w f hf.1

end Langlands.KazhdanPatterson.KPRankTwoAdelicCoverData
