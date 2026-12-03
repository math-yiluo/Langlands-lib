import Langlands.Global.Arithmetic.HenniartRegularHeckeInductionDatum
import Langlands.Global.Arithmetic.HenniartHarrisDatumJointClosureSpacedStatement

/-! # Regular Hecke induction with the auxiliary stabilizer over a joint closure -/

noncomputable section

set_option autoImplicit false

universe uK uW uP

namespace Langlands.Global

open NumberField Langlands.Weil.Local Langlands.Global.CompletionPadic
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Global.RelativeWeilGroup
open Langlands.LocalFactor.CommonClosure Langlands.VirtualRepresentation Langlands.Automorphic
open GeneralPosition
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

/-- The distinguished-place induction with the exact Weil stabilizer of the auxiliary
component over the Galois closure of `B·Taux`. -/
theorem exists_regularHeckeInduction_datum_at_with_jointClosure
    (hHarris : Harris.Proposition48ExactStabilizerSpacedStatement.{uK, 0, 0, 0, uP})
    (hRealize : HarrisDatumCharacterRealizationJointClosureSpacedStatement.{uK, 0, 0, 0})
    (hccre : LocalClassField.CommonClosureReciprocityExistence.{uK})
    {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p)
    {F : Type} [Field F] [NumberField F] [IsCMField F] [CompactSpace (AdeleQuotient F)]
    (v : FinitePlace F) (ι : FiniteCompletion F v ≃+* K.Carrier)
    (hι : letI := K.canonicalTopology; Continuous ι)
    (hιs : letI := K.canonicalTopology; Continuous ι.symm) (h : residuePrime v = p)
    (B Taux : Extension K) {D Lg : Type} [Field D] [Field Lg] [NumberField D] [NumberField Lg]
    [IsCMField D] [IsCMField Lg] [Algebra F D] [Algebra F Lg] [Algebra D Lg]
    (K₀ : IntermediateField ℚ F) (P Ps : Harris.PlaceDatum K B F D Lg)
    (φ : FiniteCompletion D P.v' ≃+* B.field) (φs : FiniteCompletion D Ps.v' ≃+* B.field)
    (θ : (Lg ≃ₐ[F] Lg) ≃*
      ((galoisClosure K B).field ≃ₐ[K.Carrier] (galoisClosure K B).field))
    (hconf : Harris.IsPairedPlaceConfiguration K₀ P Ps φ φs θ)
    (hEven : Harris.HasEvenRealDegree F) (hPv : P.v = v)
    (hPiso : ∀ x : F, P.iso (algebraMap F (FiniteCompletion F P.v) x) =
      ι (algebraMap F (FiniteCompletion F v) x))
    (A : Extension (padicField v))
    (hA : ∀ y : localWeilGroup K,
      completionWeilTransport v h K (completionAlgEquivOfContinuous v K h ι hιs) y ∈
          weilSubgroup (padicField v) A ↔ y ∈ weilSubgroup K B)
    (η : weilSubgroup (padicField v) A →ₜ* ℂˣ) (hη : ∀ a, ‖(η a : ℂ)‖ = 1) :
    ∃ (e : ReciprocityFamily K) (χ χs : FieldCharacter K B)
      (u : FinitePlace D) (_ : u.asIdeal.LiesOver v.asIdeal)
      (_ : Subsingleton (AdelicFunctoriality.FinitePlacesAbove D v))
      (ξ : HeckeCharacter D) (r : ℕ) (π : CuspidalOperatorRealization.IsoClass F r)
      (eu : LocalFactor.RankOne.ReciprocityCandidate (towerPadicField v u)) (z : ℂˣ),
      NormalizedReciprocity K e ∧
      Harris.IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ ∧
      HasExactWeilStabilizerOver K B Taux (weilCharacter K e B χs) ∧
      Harris.IsRelativelyRegular F ξ ∧ Harris.IsConjugateInverse ξ ∧
      π.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ ∧
      LocalClassField.GeometricWeilReciprocityRelation (towerPadicField v u)
        (towerPadicField v u).canonicalTopologicalData eu ∧ ‖(z : ℂ)‖ = 1 ∧
      haveI := weilSubgroup_finiteIndex (padicField v) A
      ExactGrothendieckGroup.continuousTwist (localUnramifiedCharacter (padicField v) z)
        (ExactGrothendieckGroup.continuousInduceAlong (completionWeilMap v u)
          (extensionWeilMap_isOpenEmbedding _ _ _)
          (ExactGrothendieckGroup.characterClass.{0, uW}
            (LocalFactor.RankOne.weilCharacter (towerPadicField v u) eu
              (quasicharacterAt u (residuePrime_eq v u) (ξ.finiteComponent u))))) =
        ExactGrothendieckGroup.continuousInduce (weilSubgroup (padicField v) A)
          (weilSubgroup_open _ A) (ExactGrothendieckGroup.characterClass.{0, uW} η) :=
  exists_regularHeckeInduction_datum_at_with_character_property.{uK, uW, uP}
    hHarris hccre K v ι hι hιs h B K₀ P Ps φ φs θ hconf
    (fun e χs => HasExactWeilStabilizerOver K B Taux (weilCharacter K e B χs))
    (hRealize K B Taux F D Lg K₀ P Ps φ φs θ hconf) hEven hPv hPiso A hA η hη

end Langlands.Global
