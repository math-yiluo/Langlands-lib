import Langlands.BaseChange.TwistedCharacter.ParabolicOrbitSigmaMeasure
import Langlands.BaseChange.TwistedCharacter.StandardTraceFamily
import Langlands.Representation.Induction.CompactAutomorphism
import Langlands.Representation.Induction.SplitStagesAutomorphism

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Langlands.BaseChange

open GeneralLinear Geometric Induction QuotientIntegration TwistedLocalDescent
open MeasureTheory MeasureTheory.Measure
open Representation (Coinvariants)

universe u v z

section Coefficient

variable {F : Type u} [Field F] [TopologicalSpace F]
  {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [IsModuleTopology F E]
  (σ : E ≃ₐ[F] E) {n : ℕ} (B C : BlockShape n) (w : Equiv.Perm (Fin n))
  {V : Type z} [AddCommGroup V] [Module ℂ V]
  (χ : B.Levi E →* ℂˣ) (hχ : ∀ m, χ (leviAut σ B m) = χ m)
  {ρ : Representation ℂ (B.Levi E) V}
  (A : ρ.Equiv (ρ.comp (leviAut σ B).toMonoidHom))

local notation "H" => parabolicOrbitStabilizer E B C w
local notation "I" => parabolicOrbitNestedIntersection E B C w
local notation "α" => parabolicContinuousAut C σ
local notation "αN" => parabolicOrbitNestedKernelAut σ B C w
local notation "hH" => parabolicAut_mem_orbitStabilizer_iff σ B C w (entrywiseAut_permutation σ w)
local notation "hI" => parabolicOrbitNestedIntersectionStable σ B C w (entrywiseAut_permutation σ w)
local notation "τ" => parabolicOrbitCoefficient E B C w χ ρ
local notation "τI" => parabolicOrbitNestedCoefficient E B C w χ ρ

/-- The source operator intertwines the actual orbit coefficient and
its pullback through the stabilizer automorphism. -/
def parabolicOrbitCoefficientSigmaEquiv :
    Representation.Equiv τ (automorphismInducing H α hH τ) :=
  Representation.Equiv.mk A.toLinearEquiv (by
    intro g
    apply LinearMap.ext
    intro vector
    let e := twistTwistedIntertwiner (leviAut σ B) χ hχ A
    have h := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap
      (parabolicOrbitToSourceLevi E B C w g) vector
    change A (τ g vector) = τ (subgroupAutomorphism H α hH g) (A vector)
    change A (τ g vector) =
      twist χ ρ (parabolicOrbitToSourceLevi E B C w (subgroupAutomorphism H α hH g))
        (A vector)
    have sourceCovariance :
        parabolicOrbitToSourceLevi E B C w (subgroupAutomorphism H α hH g) =
          leviAut σ B (parabolicOrbitToSourceLevi E B C w g) :=
      parabolicOrbitToSourceLevi_parabolicAut σ B C w (entrywiseAut_permutation σ w) g
    rw [sourceCovariance]
    exact h)

/-- Inverse pullback and coefficient transport on the actual compact
orbit representation. -/
def parabolicOrbitCompactSigmaIntertwiner :
    (compactInduced H τ).Equiv ((compactInduced H τ).comp (parabolicContinuousAut C σ).toMonoidHom) :=
  (compactInducedEquiv H (parabolicOrbitCoefficientSigmaEquiv σ B C w χ hχ A)).trans
    (precomposeCompactInducedEquiv H α hH τ).symm

theorem parabolicOrbitCompactSigmaIntertwiner_eval
    (f : CompactFunctions H τ) (g : C.parabolic E) :
    eval H τ (parabolicOrbitCompactSigmaIntertwiner σ B C w χ hχ A f).val g =
      A (eval H τ f.val (ContinuousMulEquiv.symm α g)) :=
  rfl

/-- The linear map on the nested intersection coinvariants takes the
class of a vector to the class of its image under the source operator. -/
def parabolicOrbitNestedSigmaMap : Module.End ℂ (Coinvariants τI) := by
  let incl := (parabolicOrbitNestedInclusion E B C w).comp
    (parabolicOrbitNestedIntersectionInclusion E B C w)
  let action := subgroupAutomorphism I αN hI
  let e := parabolicOrbitCoefficientSigmaEquiv σ B C w χ hχ A
  refine Coinvariants.lift τI ((Coinvariants.mk τI).comp A.toLinearMap) ?_
  intro g
  apply LinearMap.ext
  intro vector
  have hincl : incl (action g) = subgroupAutomorphism H α hH (incl g) :=
    Subtype.ext (parabolicOrbitNestedKernelAut_val σ B C w g.val)
  have hintertwines := Representation.IntertwiningMap.isIntertwining _ _ e.toIntertwiningMap
    (incl g) vector
  change A (τ (incl g) vector) =
    τ (subgroupAutomorphism H α hH (incl g)) (A vector) at hintertwines
  rw [← hincl] at hintertwines
  change Coinvariants.mk τI (A (τ (incl g) vector)) = Coinvariants.mk τI (A vector)
  rw [hintertwines]
  exact Coinvariants.mk_self_apply τI (action g) (A vector)

@[simp]
theorem parabolicOrbitNestedSigmaMap_mk (vector : V) :
    parabolicOrbitNestedSigmaMap σ B C w χ hχ A (Coinvariants.mk τI vector) =
      Coinvariants.mk τI (A vector) :=
  rfl

end Coefficient

section Integral

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {E : PadicField.{v} p} [Algebra F E.Carrier]
  (T : E.TopologicalData) {n : ℕ} (B C : BlockShape n) (w : Equiv.Perm (Fin n))

local notation "H" => parabolicOrbitStabilizer E.Carrier B C w
local notation "K" => parabolicOrbitStagesQuotient E.Carrier B C w
local notation "N" => MonoidHom.ker (parabolicOrbitStagesRetraction E.Carrier B C w)
local notation "I" => parabolicOrbitNestedIntersection E.Carrier B C w
local notation "χ" => T.leviHalfModulus B
local notation "τ(" S ")" => parabolicOrbitCoefficient E.Carrier B C w χ (SmoothRep.representation S)
local notation "τK(" S ")" =>
  parabolicOrbitIntegratedCoefficient E.Carrier B C w χ (SmoothRep.representation S)

/-- On every target Levi point the actual compact orbit comparison
intertwines the entrywise action, using the supplied quotient measure. -/
def ParabolicOrbitIntegralSigmaCovariance : Prop := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  exact ∀ [hModule : IsModuleTopology F E.Carrier]
    (σ : E.Carrier ≃ₐ[F] E.Carrier) (d : ℕ), d ≠ 0 → σ ^ d = 1 →
    ∀ (m : ParabolicOrbitIntegralMeasures E.Carrier B C w)
      (S : SmoothRep.{0,v,z} ℂ (B.Levi E.Carrier))
      (A : S.representation.Equiv (S.representation.comp (leviAut σ B).toMonoidHom))
      (f : CompactFunctions H τ(S)) (l : C.Levi E.Carrier),
      let hχ := leviHalfModulus_leviAut_padic T hModule σ B
      let comparison := T.parabolicOrbitCompactIntegralEquiv B C w m S
      let quotientMk := Coinvariants.mk ((compactInduced H τ(S)).comp
        (C.leviProjection E.Carrier).ker.subtype)
      let f' := parabolicOrbitCompactSigmaIntertwiner σ B C w χ hχ A f
      eval K τK(S) (comparison (quotientMk f')).val (leviAut σ C l) =
        parabolicOrbitNestedSigmaMap σ B C w χ hχ A
          (eval K τK(S) (comparison (quotientMk f)).val l)

theorem parabolicOrbitIntegralSigmaCovariance :
    ParabolicOrbitIntegralSigmaCovariance.{u,v,z} (F := F) T B C w := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  let := T.fieldT2
  let := T.generalLinearLocallyCompactSpace n
  let := T.parabolicLocallyCompactSpace C
  let := T.unipotentRadicalLocallyCompactSpace C
  let : LocallyCompactSpace N :=
    (parabolicOrbitNestedRadicalEquiv E.Carrier B C w).toHomeomorph.isClosedEmbedding.locallyCompactSpace
  let : MeasurableSpace N := borel N
  let : BorelSpace N := ⟨rfl⟩
  let : MeasurableSpace I := borel I
  let : BorelSpace I := ⟨rfl⟩
  let : MeasurableSpace (QuotientIntegration.LeftQuotient I) := borel _
  let : BorelSpace (QuotientIntegration.LeftQuotient I) := ⟨rfl⟩
  intro hModule σ d hd hσ m S A f l
  let := m.kernelHaar
  let := m.kernelRegular
  let := m.kernelRight
  let := m.intersectionHaar
  let := m.intersectionRegular
  let := m.intersectionRight
  let := m.quotientFinite
  let hχ := leviHalfModulus_leviAut_padic T hModule σ B
  have hτ : IsSmooth τ(S) :=
    isSmooth_comp (parabolicOrbitToSourceLevi E.Carrier B C w)
      (continuous_parabolicOrbitToSourceLevi E.Carrier B C w)
      ((isSmooth_twist_iff χ S.representation (T.isOpen_ker_leviHalfModulus B)).mpr S.isSmooth)
  have hClosed : IsClosed ((C.leviProjection E.Carrier).ker : Set (C.parabolic E.Carrier)) :=
    isClosed_singleton.preimage (C.leviProjectionContinuous E.Carrier).continuous
  have hMeasure := parabolicOrbitSigmaMeasurePreserving T B C w σ m hd hσ
  exact splitStagesCompactEvalCovariance_of_measurePreserving
    (C.leviProjection E.Carrier) (C.leviInParabolic E.Carrier)
    (C.leviProjection_section E.Carrier)
    (C.leviProjectionContinuous E.Carrier).continuous
    (C.leviInParabolicContinuous E.Carrier).continuous
    (parabolicOrbitStages E.Carrier B C w) H
    (parabolicOrbitStages_kernel_le E.Carrier B C w)
    (parabolicOrbitStabilizer_le_stages E.Carrier B C w)
    (isClosed_parabolicOrbitStages E.Carrier B C w)
    (isClosed_parabolicOrbitStabilizer E.Carrier B C w)
    (parabolicOrbitStages_section_mem E.Carrier B C w) τ(S) hτ
    m.quotient (T.parabolicOrbitNestedKernel_compactOpenBasis B C w)
    m.kernel m.intersection m.compatible hClosed (T.parabolicOrbitParabolic_compactOpenBasis C)
    (parabolicContinuousAut C σ) (parabolicOrbitNestedKernelAut σ B C w)
    (parabolicOrbitNestedIntersectionStable σ B C w (entrywiseAut_permutation σ w))
    (parabolicOrbitNestedKernelAut_val σ B C w) hMeasure A.toLinearMap
    (parabolicOrbitNestedSigmaMap σ B C w χ hχ A)
    (parabolicOrbitNestedSigmaMap_mk σ B C w χ hχ A)
    f (parabolicOrbitCompactSigmaIntertwiner σ B C w χ hχ A f)
    (parabolicOrbitCompactSigmaIntertwiner_eval σ B C w χ hχ A f)
    (leviAut σ C l) l (parabolicAut_leviInParabolic σ C l)

end Integral

end Langlands.BaseChange
