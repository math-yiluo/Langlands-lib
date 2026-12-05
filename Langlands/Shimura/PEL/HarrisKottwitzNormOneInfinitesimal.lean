import Langlands.Algebra.EnvelopingCenterQuotients
import Langlands.Algebra.EnvelopingCharacterShift
import Langlands.Algebra.HarishChandra.LeviComponentFacts
import Langlands.Shimura.PEL.HarrisKottwitzRealTests
import Langlands.Shimura.Unitary.HarrisUnitaryRelativeCohomology
import Langlands.Shimura.Unitary.SimilitudeLieChart

/-! # Norm-one restriction of the Harris infinitesimal character -/

noncomputable section

open NumberField Algebra
open Langlands.Algebra

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

/-- Two actions have a common infinitesimal character if each central element
of the enveloping algebra acts by the same scalar in both actions. -/
def HasCommonInfinitesimalCharacter {𝔩 V V' : Type*}
    [LieRing 𝔩] [LieAlgebra ℂ 𝔩] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup V'] [Module ℂ V']
    (π : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ V) (π' : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ V') : Prop :=
  ∀ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ 𝔩), ∃ c : ℂ,
    UniversalEnvelopingAlgebra.lift ℂ π z = c • 1 ∧
    UniversalEnvelopingAlgebra.lift ℂ π' z = c • 1

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

open scoped Classical TensorProduct

local notation "I" => E →+* ℝ
local notation "𝔤" => D.complexLieAlgebra
local notation "𝔲" => HarrisUnitaryLieAlgebra n I
local notation "φ" => D.complexLieChartEquiv C
local notation "U𝔤" => UniversalEnvelopingAlgebra ℂ 𝔤
local notation "U𝔲" => UniversalEnvelopingAlgebra ℂ 𝔲

/-- Inclusion of the norm-one Lie algebra in the actual complexified Lie algebra. -/
def normOneLieInclusion : 𝔲 →ₗ⁅ℂ⁆ 𝔤 :=
  (φ).symm.toLieHom.comp (harrisUnitaryLieInclusion n I)

/-- The norm-one Lie projection in the actual archimedean model. -/
def normOneLieProjection : 𝔤 →ₗ⁅ℂ⁆ 𝔲 :=
  (harrisUnitaryLieProjection n I).comp (φ).toLieHom

/-- The split-centre generator, with real tangent the diagonal identity. -/
def splitCentreLieGenerator : 𝔤 :=
  (φ).symm (harrisSplitCentralLieGenerator n I)

private def splitCoordinate : 𝔤 →ₗ[ℂ] ℂ where
  toFun X := (φ X).factor / 2
  map_add' X Y := by
    rw [map_add]
    exact add_div _ _ _
  map_smul' c X := by
    rw [map_smul]
    exact mul_div_assoc _ _ _

local notation "inc" => normOneLieInclusion D C
local notation "proj" => normOneLieProjection D C
local notation "Z" => splitCentreLieGenerator D C

@[simp] theorem normOneLieProjection_inclusion (Y : 𝔲) : proj (inc Y) = Y := by
  change harrisUnitaryLieProjection n I (φ ((φ).symm (harrisUnitaryLieInclusion n I Y))) = Y
  rw [LieEquiv.apply_symm_apply, harrisUnitaryLieProjection_inclusion]

private theorem splitCoordinate_inclusion (Y : 𝔲) : splitCoordinate D C (inc Y) = 0 := by
  change (φ ((φ).symm (harrisUnitaryLieInclusion n I Y))).factor / 2 = 0
  rw [LieEquiv.apply_symm_apply]
  exact zero_div _

private theorem splitCoordinate_lie (X Y : 𝔤) : splitCoordinate D C ⁅X, Y⁆ = 0 := by
  change (φ ⁅X, Y⁆).factor / 2 = 0
  rw [LieEquiv.map_lie, HarrisLieAlgebra.lie_def]
  change ((φ X).factor * (φ Y).factor - (φ Y).factor * (φ X).factor) / 2 = 0
  rw [mul_comm (φ X).factor, sub_self, zero_div]

private theorem sub_normOneLieProjection (X : 𝔤) :
    X - inc (proj X) = splitCoordinate D C X • Z := by
  apply (φ).injective
  change φ (X - (φ).symm (harrisUnitaryLieInclusion n I
    (harrisUnitaryLieProjection n I (φ X)))) = φ (splitCoordinate D C X • Z)
  rw [map_sub, map_smul, splitCentreLieGenerator, LieEquiv.apply_symm_apply,
    LieEquiv.apply_symm_apply]
  exact harrisLie_sub_unitaryProjection n I (φ X)

private theorem splitCentreLieGenerator_lie (X : 𝔤) : ⁅Z, X⁆ = 0 := by
  apply (φ).injective
  change φ ⁅Z, X⁆ = φ 0
  rw [LieEquiv.map_lie, map_zero, splitCentreLieGenerator, LieEquiv.apply_symm_apply,
    HarrisLieAlgebra.lie_def, sub_eq_zero]
  apply HarrisLieAlgebra.ext
  · exact mul_comm _ _
  · change (1 : I → Matrix (Fin n) (Fin n) ℂ) * (φ X).matrices = (φ X).matrices * 1
    rw [one_mul, mul_one]

private theorem splitCentreLieGenerator_mem_center :
    UniversalEnvelopingAlgebra.ι ℂ Z ∈ Subalgebra.center ℂ U𝔤 := by
  apply Langlands.Algebra.HarishChandra.mem_center_of_commute_ι
  intro X
  symm
  apply sub_eq_zero.mp
  rw [← Ring.lie_def, ← LieHom.map_lie, splitCentreLieGenerator_lie, map_zero]

private theorem splitComplement_lie (X : 𝔤) (Y : 𝔲) : ⁅X - inc (proj X), inc Y⁆ = 0 := by
  rw [sub_normOneLieProjection, smul_lie (M := 𝔤) (splitCoordinate D C X) Z (inc Y),
    splitCentreLieGenerator_lie, smul_zero]

private def evaluateSplitCentre (c : ℂ) : U𝔤 →ₐ[ℂ] U𝔲 :=
  (LieEnvelopingEquiv.map proj).comp
    (EnvelopingCharacterShift.shift (c • splitCoordinate D C) fun X Y => by
      rw [LinearMap.smul_apply, splitCoordinate_lie, smul_zero])

private theorem evaluateSplitCentre_ι (c : ℂ) (X : 𝔤) :
    evaluateSplitCentre D C c (UniversalEnvelopingAlgebra.ι ℂ X) =
      UniversalEnvelopingAlgebra.ι ℂ (proj X) + algebraMap ℂ U𝔲 (c * splitCoordinate D C X) := by
  simp only [evaluateSplitCentre, AlgHom.comp_apply, EnvelopingCharacterShift.shift_ι,
    map_add, LieEnvelopingEquiv.map_generator, AlgHom.commutes, LinearMap.smul_apply, smul_eq_mul]

private theorem evaluateSplitCentre_surjective (c : ℂ) :
    Function.Surjective (evaluateSplitCentre D C c) := by
  have h : (evaluateSplitCentre D C c).comp (LieEnvelopingEquiv.map inc) =
      AlgHom.id ℂ U𝔲 := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro Y
    change evaluateSplitCentre D C c (LieEnvelopingEquiv.map inc
      (UniversalEnvelopingAlgebra.ι ℂ Y)) = UniversalEnvelopingAlgebra.ι ℂ Y
    rw [LieEnvelopingEquiv.map_generator, evaluateSplitCentre_ι, normOneLieProjection_inclusion,
      splitCoordinate_inclusion, mul_zero, map_zero, add_zero]
  exact fun z => ⟨LieEnvelopingEquiv.map inc z, AlgHom.congr_fun h z⟩

private theorem evaluateSplitCentre_mem_center (c : ℂ) (z : Subalgebra.center ℂ U𝔤) :
    evaluateSplitCentre D C c z ∈ Subalgebra.center ℂ U𝔲 := by
  apply Subalgebra.mem_center_iff.mpr
  intro v
  obtain ⟨u, rfl⟩ := evaluateSplitCentre_surjective D C c v
  rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp z.property u]

variable {V V' : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']

private theorem lift_comp_normOneLieInclusion (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (UniversalEnvelopingAlgebra.lift ℂ π).comp (LieEnvelopingEquiv.map inc) =
      UniversalEnvelopingAlgebra.lift ℂ (π.comp inc) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro Y
  change UniversalEnvelopingAlgebra.lift ℂ π
      (LieEnvelopingEquiv.map inc (UniversalEnvelopingAlgebra.ι ℂ Y)) =
    UniversalEnvelopingAlgebra.lift ℂ (π.comp inc) (UniversalEnvelopingAlgebra.ι ℂ Y)
  simp only [LieEnvelopingEquiv.map_generator, UniversalEnvelopingAlgebra.lift_ι_apply,
    LieHom.comp_apply]

private theorem lift_eq_evaluateSplitCentre (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) {c : ℂ}
    (hπ : π Z = c • 1) :
    UniversalEnvelopingAlgebra.lift ℂ π =
      (UniversalEnvelopingAlgebra.lift ℂ (π.comp inc)).comp (evaluateSplitCentre D C c) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change UniversalEnvelopingAlgebra.lift ℂ π (UniversalEnvelopingAlgebra.ι ℂ X) =
    UniversalEnvelopingAlgebra.lift ℂ (π.comp inc)
      (evaluateSplitCentre D C c (UniversalEnvelopingAlgebra.ι ℂ X))
  rw [evaluateSplitCentre_ι, map_add, AlgHom.commutes, UniversalEnvelopingAlgebra.lift_ι_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, Algebra.algebraMap_eq_smul_one]
  have h := congrArg π (sub_normOneLieProjection D C X)
  rw [map_sub, map_smul, hπ, smul_smul, mul_comm (splitCoordinate D C X)] at h
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- Matching the full infinitesimal characters is equivalent to matching the
norm-one infinitesimal characters and the split-centre scalar. -/
def HarrisNormOneInfinitesimalCharacterStatement
    (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (π' : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V') : Prop :=
  HasCommonInfinitesimalCharacter π π' ↔
    (∃ c : ℂ, π Z = c • 1 ∧ π' Z = c • 1) ∧
    HasCommonInfinitesimalCharacter (π.comp inc) (π'.comp inc)

theorem harrisNormOneInfinitesimalCharacter
    (π : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V) (π' : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V') :
    HarrisNormOneInfinitesimalCharacterStatement D C π π' := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · simpa only [UniversalEnvelopingAlgebra.lift_ι_apply] using
        h ⟨_, splitCentreLieGenerator_mem_center D C⟩
    · intro z
      let j := LieEnvelopingEquiv.centerMapOfComplement inc proj (splitComplement_lie D C)
      obtain ⟨c, hπ, hπ'⟩ := h (j z)
      refine ⟨c, ?_, ?_⟩
      · exact (AlgHom.congr_fun (lift_comp_normOneLieInclusion D C π) z.val).symm.trans hπ
      · exact (AlgHom.congr_fun (lift_comp_normOneLieInclusion D C π') z.val).symm.trans hπ'
  · rintro ⟨⟨c, hπ, hπ'⟩, h⟩ z
    obtain ⟨s, hs, hs'⟩ := h ⟨_, evaluateSplitCentre_mem_center D C c z⟩
    exact ⟨s, (AlgHom.congr_fun (lift_eq_evaluateSplitCentre D C π hπ) z.val).trans hs,
      (AlgHom.congr_fun (lift_eq_evaluateSplitCentre D C π' hπ') z.val).trans hs'⟩

private def negativeTranspose {𝔩 V : Type*} [LieRing 𝔩] [LieAlgebra ℂ 𝔩]
    [AddCommGroup V] [Module ℂ V] (d : 𝔩 →ₗ⁅ℂ⁆ Module.End ℂ V) :
    𝔩 →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ V) where
  toFun X := -(d X).dualMap
  map_add' X Y := by
    ext f x
    simp [LinearMap.dualMap_apply, add_comm]
  map_smul' c X := by
    ext f x
    simp [LinearMap.dualMap_apply]
  map_lie' {X Y} := by
    rw [LieHom.map_lie]
    ext f x
    simp [LieRing.of_associative_ring_bracket, LinearMap.dualMap_apply, Module.End.mul_apply,
      neg_sub]

variable {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {W : Type a} [AddCommGroup W] [Module L W]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation W)

/-- The negative-transpose action on the dual of the complex coefficient module. -/
def coefficientDualLie : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ (Module.Dual ℂ (ℂ ⊗[L] W)) :=
  negativeTranspose (D.coefficientLie ρ)

theorem hasDualInfinitesimalCharacter_iff_normOne (P : RealRepresentation.{u,v,w,h} D C) :
    HasDualInfinitesimalCharacter D C ρ P ↔
      (∃ c : ℂ, coefficientDualLie D ρ Z = c • 1 ∧ P.lie Z = c • 1) ∧
      HasCommonInfinitesimalCharacter ((coefficientDualLie D ρ).comp inc) (P.lie.comp inc) :=
  harrisNormOneInfinitesimalCharacter D C (coefficientDualLie D ρ) P.lie

end Langlands.Shimura.KottwitzReal
