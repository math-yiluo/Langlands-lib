import Langlands.Representation.Archimedean.CompactMatrixCoefficientProjection
import Langlands.Representation.Archimedean.AdmissibleGKInflation
import Langlands.Representation.Archimedean.CompactFiniteDerivativeClosure
import Langlands.Representation.Category.FiniteIndexRestriction
import Langlands.Shimura.PEL.HarrisGKDeterminationCompact

/-! # Finite-rank compact averaging for Harris representations -/

noncomputable section

open Algebra NumberField MeasureTheory
open Langlands.Archimedean Langlands.CompactRepresentativeWeights Langlands.FiniteVectors
open scoped MonoidAlgebra

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 20000

namespace Langlands.Shimura.KottwitzReal

section Abstract

variable {K V : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V] [Nontrivial V]
  (ν : Measure K) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
  (R : K →* (V →L[ℂ] V)) (hR : IsContinuousRepresentation R)

local notation "Rₗ" => ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp R

set_option maxHeartbeats 150000 in
include hR in
private theorem exists_projection_of_dense_finite
    (hd : Dense ((FiniteVectors.subrepresentation Rₗ).toSubmodule : Set V))
    (hadm : IsAdmissibleGKModule Rₗ) :
    ∃ a : C(K, ℂ), IsFiniteVector leftRegular a ∧
      let Q := compactAverage ν hR a
      Q ≠ 0 ∧ (∀ x, Q (Q x) = Q x) ∧ FiniteDimensional ℂ Q.toLinearMap.range := by
  let S := (FiniteVectors.subrepresentation Rₗ).toSubmodule
  obtain ⟨x, hx, hx₀⟩ : ∃ x ∈ S, x ≠ 0 := by
    by_contra! h
    obtain ⟨y, hy⟩ := exists_ne (0 : V)
    exact hy (closure_minimal (s := (S : Set V)) (t := {0})
      (fun z hz => h z hz) isClosed_singleton (hd y))
  let U := orbitSubrepresentation Rₗ x
  let : FiniteDimensional ℂ U.toSubmodule := hx
  let : Nontrivial U.toSubmodule :=
    ⟨⟨⟨x, self_mem_orbitSpan Rₗ x⟩, 0, fun he => hx₀ (congrArg Subtype.val he)⟩⟩
  let : IsArtinian ℂ U.toRepresentation.asModule :=
    isArtinian_of_injective U.toRepresentation.asModuleEquiv.toLinearMap
      U.toRepresentation.asModuleEquiv.injective
  let : IsArtinian ℂ[K] U.toRepresentation.asModule :=
    isArtinian_of_tower ℂ inferInstance
  let e := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := U.toRepresentation)
  let : IsAtomic (Subrepresentation U.toRepresentation) := e.isAtomic_iff.mpr inferInstance
  let : Nontrivial (Subrepresentation U.toRepresentation) :=
    nontrivial_of_ne ⊥ ⊤ fun h => bot_ne_top
      (show (⊥ : Submodule ℂ U.toSubmodule) = ⊤ from congrArg Subrepresentation.toSubmodule h)
  obtain ⟨T, hT⟩ := IsAtomic.exists_atom (Subrepresentation U.toRepresentation)
  let W := T.toSubmodule
  let τ := T.toRepresentation
  let : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr
    (fun h => hT.ne_bot (Subrepresentation.toSubmodule_injective h))
  let : FiniteDimensional ℂ W := inferInstanceAs (FiniteDimensional ℂ T.toSubmodule)
  let : τ.IsIrreducible := Langlands.FiniteIndexRestriction.isIrreducible_toRepresentation_of_isAtom T hT
  have hτ : Continuous (fun p : K × W => τ p.1 p.2) := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact hR.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))
  let j : τ.IntertwiningMap Rₗ :=
    (U.toSubmodule.subtype.comp W.subtype).intertwiningMap_of_isIntertwiningMap τ Rₗ fun _ _ => rfl
  have hj : Function.Injective j :=
    U.toSubmodule.injective_subtype.comp W.injective_subtype
  let : FiniteDimensional ℂ (τ.IntertwiningMap Rₗ) :=
    finiteDimensional_intertwiningMap_of_isAdmissible τ Rₗ
      (fun y ℓ => ℓ.continuous_of_finiteDimensional.comp
        (hτ.comp (continuous_id.prodMk continuous_const))) hadm
  exact exists_compactAverage_projection τ hτ ν R hR j hj

end Abstract

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "Kc" => harrisCompactFactor D C

variable (P : RealRepresentation.{u,v,w,h} D C)

/-- The Harris action restricted to the multiplier-one compact subgroup. -/
abbrev harrisCompactAction : Kc →* (P.Space →L[ℂ] P.Space) :=
  P.action.comp (Subgroup.subtype Kc)

/-- Continuity of the action on the compact factor. -/
theorem continuous_harrisCompactAction :
    IsContinuousRepresentation (harrisCompactAction D C P) :=
  P.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)

/-- A centrally covariant Harris representation has a finite-translation weight on
the compact factor whose probability Haar average is a nonzero finite-rank idempotent. -/
theorem exists_harrisCompactAverage_projection [Module.Finite ℚ A]
    [CompactSpace ↥Kc] [SecondCountableTopology ↥Kc] [MeasurableSpace ↥Kc] [BorelSpace ↥Kc]
    (ν : Measure Kc) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    {ξ : Subgroup.center G →* ℂˣ} (hξ : HasCentralCharacter σ P.linearAction ξ) :
    ∃ a : C(Kc, ℂ), IsFiniteVector leftRegular a ∧
      let Q := compactAverage ν (continuous_harrisCompactAction D C P) a
      Q ≠ 0 ∧ (∀ x, Q (Q x) = Q x) ∧ FiniteDimensional ℂ Q.toLinearMap.range := by
  let : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
  let : Nontrivial P.Space := P.irreducible.1
  have hd : Dense
      ((FiniteVectors.subrepresentation (normCompactRepresentation Kc P.action)).toSubmodule :
        Set P.Space) :=
    dense_normCompactFinite_of_dense_weights P.action P.continuous_action Kc ν
      (dense_harrisCompactFactor_finiteWeights D C)
  exact exists_projection_of_dense_finite ν (harrisCompactAction D C P)
    (continuous_harrisCompactAction D C P) hd (isAdmissible_harrisCompactFactor P hξ)

end Langlands.Shimura.KottwitzReal
