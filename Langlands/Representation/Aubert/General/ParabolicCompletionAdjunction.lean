import Langlands.Representation.Aubert.General.SmoothLeviCompletionInvariants
import Langlands.Representation.Geometric.CompactSmoothComparison
import Langlands.Representation.Hecke.CompactInductionCompletionAdjunction
import Langlands.Representation.Induction.Equivalences
import Langlands.Representation.Smooth.RenardTwistEquivalenceProof
import Langlands.Representation.Twist.PullbackProof

/-! # Parabolic induction and the smooth fixed completion -/

set_option autoImplicit false

noncomputable section

open CategoryTheory MeasureTheory
open scoped NNReal

namespace Langlands.Aubert.General.IsSemidirectDecomposition

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [NonarchimedeanGroup G] [LocallyCompactSpace G]
  {P M U : Subgroup G} [LocallyCompactSpace P] (h : IsSemidirectDecomposition P M U)

private theorem relativeModularCharacter_eq_sq (hU : IsClosed (U : Set G))
    (hModG : ∀ g : G, Measure.modularCharacter g = 1)
    (hModP : ∀ p : P, Measure.modularCharacter p =
      (HaarModulus.closedRestrictCharacter U hU P h.le_normalizer p : ℝ≥0)) :
    (Hecke.Homomorphism.relativeModularCharacter P.subtype continuous_subtype_val).toMonoidHom =
      HaarModulus.closedHalfCharacter U hU P h.le_normalizer ^ 2 := by
  apply MonoidHom.ext
  intro p
  have hsq : HaarModulus.closedHalfCharacter U hU P h.le_normalizer p ^ 2 =
      Jacquet.complexCharacter (HaarModulus.closedRestrictCharacter U hU P h.le_normalizer) p := by
    let := hU.locallyCompactSpace
    rw [HaarModulus.closedHalfCharacter_eq, HaarModulus.closedRestrictCharacter_eq]
    exact HaarModulus.halfCharacter_sq U P h.le_normalizer p
  apply Units.ext
  change Hecke.haarScale p * Hecke.haarScale ((p⁻¹ : P) : G) =
    (↑(HaarModulus.closedHalfCharacter U hU P h.le_normalizer p ^ 2) : ℂ)
  rw [hsq, Jacquet.complexCharacter_apply]
  change (↑(Measure.modularCharacter p : ℝ) : ℂ) *
    (↑(Measure.modularCharacter ((p⁻¹ : P) : G) : ℝ) : ℂ) = _
  rw [hModP p, hModG ((p⁻¹ : P) : G), NNReal.coe_one, Complex.ofReal_one, mul_one]

variable [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (hp : Continuous h.projection) (hP : IsClosed (P : Set G))
  (μG : Measure G) [μG.IsHaarMeasure] (μP : Measure P) [μP.IsHaarMeasure]

/-- Inflation followed by relative modular compact induction is left adjoint to
smooth Levi vectors in the unipotent-fixed ambient completion. -/
def compactModularInductionLeviCompletionAdjunction :
    (MixedProductTensor.pullbackFunctor h.projection hp ⋙ SmoothRep.toRep ⋙
      Induction.normalizedCompactInductionFunctor.{0, uG, max uG uV} P
        (Hecke.Homomorphism.relativeModularCharacter P.subtype continuous_subtype_val)) ⊣
      (CompactCompletion.fixedFunctor U M.subtype (fun m => h.levi_le_normalizer m.property) ⋙
        SmoothRep.smoothPartFunctor ℂ M) :=
  Adjunction.ofNatIsoRight
    ((h.smoothInflationInvariantsAdjunction.{uG, max uG uV} hp).comp
      (Hecke.Homomorphism.compactModularInductionCompletionAdjunction.{uG, uV} μG P hP μP))
    (h.smoothLeviCompletionInvariantsIso hp)

/-- Normalized parabolic induction is left adjoint to the smooth part of the
unipotent-fixed completion twisted by the Levi half modulus. -/
def normalizedInductionCompletionAdjunction
    [CompactSpace (Induction.LeftQuotient P)] (hU : IsClosed (U : Set G))
    (hModU : IsUnimodularModulus U hU)
    (hModG : ∀ g : G, Measure.modularCharacter g = 1)
    (hModP : ∀ p : P, Measure.modularCharacter p =
      (HaarModulus.closedRestrictCharacter U hU P h.le_normalizer p : ℝ≥0)) :
    normalizedInductionFunctor.{uG, max uG uV} h hU ⊣
      (CompactCompletion.fixedFunctor U M.subtype (fun m => h.levi_le_normalizer m.property) ⋙
        SmoothRep.smoothPartFunctor ℂ M ⋙
        SmoothRep.twistFunctor (HaarModulus.closedHalfCharacter U hU M h.levi_le_normalizer)
          (HaarModulus.isOpen_ker_closedHalfCharacter U hU M h.levi_le_normalizer)) := by
  let χM := HaarModulus.closedHalfCharacter U hU M h.levi_le_normalizer
  let χP := HaarModulus.closedHalfCharacter U hU P h.le_normalizer
  have hχM : IsOpen (χM.ker : Set M) :=
    HaarModulus.isOpen_ker_closedHalfCharacter U hU M h.levi_le_normalizer
  have hχMinv : IsOpen ((χM⁻¹).ker : Set M) :=
    HaarModulus.isOpen_ker_closedInverseHalfCharacter U hU M h.levi_le_normalizer
  let e : SmoothRep.{0, uG, max uG uV} ℂ M ≌ SmoothRep.{0, uG, max uG uV} ℂ M :=
    (Renard.Smooth.CharacterTwist.equivalence χM hχM hχMinv).symm
  let ψ := Hecke.Homomorphism.relativeModularCharacter P.subtype continuous_subtype_val
  let F : SmoothRep.{0, uG, max uG uV} ℂ M ⥤ Rep.{max uG uV} ℂ P :=
    e.functor ⋙ MixedProductTensor.pullbackFunctor h.projection hp ⋙ SmoothRep.toRep ⋙ ψ.twistFunctor
  have hχ : ψ.toMonoidHom * (χM⁻¹).comp h.projection = χP := by
    rw [h.relativeModularCharacter_eq_sq hU hModG hModP]
    apply MonoidHom.ext
    intro p
    change χP p ^ 2 * (χM (h.projection p))⁻¹ = χP p
    have hproj : χP p = χM (h.projection p) :=
      DFunLike.congr_fun (closedHalfCharacter_eq_comp_projection h hU hModU) p
    rw [← hproj, pow_two, mul_assoc, mul_inv_cancel, mul_one]
  let smoothComparison : F ⋙ Induction.smoothInductionFunctor P ≅
      normalizedInductionFunctor h hU :=
    NatIso.ofComponents (fun A => SmoothRep.mkIso (Induction.smoothInducedEquiv P
      (equivOfRepresentationEq (by
        change Langlands.twist ψ.toMonoidHom ((Langlands.twist χM⁻¹ A.representation).comp
          h.projection) = Langlands.twist χP (A.representation.comp h.projection)
        rw [Langlands.twist_comp, Langlands.twist_twist, hχ])))) (by
        intro A B f
        apply ObjectProperty.hom_ext
        ext x
        rfl)
  let compactComparison := Functor.isoWhiskerLeft F (Induction.compactSmoothIso (R := ℂ) P)
  exact (e.toAdjunction.comp (h.compactModularInductionLeviCompletionAdjunction.{uG, uV}
      hp hP μG μP)).ofNatIsoLeft (compactComparison.trans smoothComparison)

end Langlands.Aubert.General.IsSemidirectDecomposition
