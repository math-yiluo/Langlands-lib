import Langlands.Algebra.HarishChandra.SplitCartanProduct
import Langlands.Representation.Archimedean.SpecialUnitaryRegularLaplacian
import Langlands.Shimura.PEL.HarrisKottwitzNormOneInfinitesimal

/-!
# Infinitesimal characters and the traceless Harris Lie algebra

An infinitesimal character on the norm-one Lie algebra consists of the character on its
traceless part and the scalar at each matrix identity direction.
-/

noncomputable section

open Langlands.Algebra Langlands.Archimedean
open LieAlgebra.SpecialLinear (sl)
open scoped BigOperators LieAlgebra.Pi

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {I : Type*}

local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "𝔲" => HarrisUnitaryLieAlgebra n I
local notation "𝔰" => (I → sl (Fin n) ℂ)
local notation "U𝔲" => UniversalEnvelopingAlgebra ℂ 𝔲
local notation "U𝔰" => UniversalEnvelopingAlgebra ℂ 𝔰

/-- Inclusion of the product of special linear Lie algebras. -/
def harrisTracelessLieInclusion : 𝔰 →ₗ⁅ℂ⁆ 𝔲 where
  toFun X := HarrisUnitaryLieAlgebra.mk fun i => (X i : Mat)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' := rfl

/-- Projection onto the traceless matrices at each place. -/
def harrisTracelessLieProjection : 𝔲 →ₗ⁅ℂ⁆ 𝔰 where
  toFun X i := slProjection ℂ (Fin n) (X.matrices i)
  map_add' X Y := funext fun i => map_add (slProjection ℂ (Fin n)) (X.matrices i) (Y.matrices i)
  map_smul' c X := funext fun i => map_smul (slProjection ℂ (Fin n)) c (X.matrices i)
  map_lie' {X Y} := funext fun i => slProjection_lie n (X.matrices i) (Y.matrices i)

local notation "inc" => harrisTracelessLieInclusion (n := n) (I := I)
local notation "proj" => harrisTracelessLieProjection (n := n) (I := I)

@[simp] theorem harrisTracelessLieProjection_inclusion (X : 𝔰) : proj (inc X) = X :=
  funext fun i => slProjection_val (X i)

private theorem complement_lie (X Y : 𝔲) : ⁅X - inc (proj X), Y⁆ = 0 := by
  apply HarrisUnitaryLieAlgebra.ext
  funext i
  change (X.matrices i - (slProjection ℂ (Fin n) (X.matrices i) : Mat)) * Y.matrices i -
    Y.matrices i * (X.matrices i - (slProjection ℂ (Fin n) (X.matrices i) : Mat)) = 0
  rw [val_slProjection, sub_sub_cancel, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self]

variable [DecidableEq I]

/-- The identity matrix at `i`, with zero components at the other places. -/
def harrisScalarLieDirection (i : I) : 𝔲 :=
  HarrisUnitaryLieAlgebra.mk (Pi.single (M := fun _ => Mat) i 1)

private theorem harrisScalarLieDirection_lie (X : 𝔲) (i : I) :
    ⁅X, harrisScalarLieDirection (n := n) i⁆ = 0 := by
  apply HarrisUnitaryLieAlgebra.ext
  funext j
  change X.matrices j * Pi.single (M := fun _ => Mat) i 1 j -
    Pi.single (M := fun _ => Mat) i 1 j * X.matrices j = 0
  by_cases h : j = i
  · subst j
    rw [Pi.single_eq_same, mul_one, one_mul, sub_self]
  · rw [Pi.single_eq_of_ne h, mul_zero, zero_mul, sub_self]

private theorem harrisScalarLieDirection_mem_center (i : I) :
    UniversalEnvelopingAlgebra.ι ℂ (harrisScalarLieDirection (n := n) i) ∈
      Subalgebra.center ℂ U𝔲 := by
  apply Langlands.Algebra.HarishChandra.mem_center_of_commute_ι
  intro X
  apply sub_eq_zero.mp
  rw [← Ring.lie_def, ← LieHom.map_lie, harrisScalarLieDirection_lie, map_zero]

variable [Fintype I]

private theorem sub_traceless (X : 𝔲) :
    X - inc (proj X) =
      ∑ i, ((X.matrices i).trace / (n : ℂ)) • harrisScalarLieDirection i := by
  apply HarrisUnitaryLieAlgebra.ext
  funext j
  change X.matrices j - (slProjection ℂ (Fin n) (X.matrices j) : Mat) =
    (∑ i, ((X.matrices i).trace / (n : ℂ)) • Pi.single (M := fun _ => Mat) i 1) j
  rw [val_slProjection, sub_sub_cancel, Fintype.card_fin, Finset.sum_apply]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.smul_apply, Pi.single_eq_same]
  · intro i _ hij
    change ((X.matrices i).trace / (n : ℂ)) • Pi.single (M := fun _ => Mat) i 1 j = 0
    rw [Pi.single_eq_of_ne hij.symm, smul_zero]
  · simp

private def traceCharacter (c : I → ℂ) : 𝔲 →ₗ[ℂ] ℂ where
  toFun X := ∑ i, ((X.matrices i).trace / (n : ℂ)) * c i
  map_add' X Y := by
    simp only [HarrisUnitaryLieAlgebra.matrices_add, Pi.add_apply, Matrix.trace_add,
      add_div, add_mul, Finset.sum_add_distrib]
  map_smul' a X := by
    simp only [HarrisUnitaryLieAlgebra.matrices_smul, Pi.smul_apply, Matrix.trace_smul,
      smul_eq_mul, mul_div_assoc, mul_assoc, Finset.mul_sum, RingHom.id_apply]

omit [DecidableEq I] in
private theorem traceCharacter_lie (c : I → ℂ) (X Y : 𝔲) :
    traceCharacter c ⁅X, Y⁆ = 0 := by
  change ∑ i, ((X.matrices i * Y.matrices i - Y.matrices i * X.matrices i).trace / (n : ℂ)) *
    c i = 0
  simp [Matrix.trace_sub, Matrix.trace_mul_comm (X.matrices _) (Y.matrices _)]

omit [DecidableEq I] in
private theorem traceCharacter_inclusion (c : I → ℂ) (X : 𝔰) :
    traceCharacter c (inc X) = 0 := by
  have h (i : I) : (X i : Mat).trace = 0 := (X i).property
  change ∑ i, ((X i : Mat).trace / (n : ℂ)) * c i = 0
  simp [h]

private def evaluateTrace (c : I → ℂ) : U𝔲 →ₐ[ℂ] U𝔰 :=
  (LieEnvelopingEquiv.map proj).comp
    (EnvelopingCharacterShift.shift (traceCharacter c) (traceCharacter_lie c))

omit [DecidableEq I] in
private theorem evaluateTrace_ι (c : I → ℂ) (X : 𝔲) :
    evaluateTrace c (UniversalEnvelopingAlgebra.ι ℂ X) =
      UniversalEnvelopingAlgebra.ι ℂ (proj X) + algebraMap ℂ U𝔰 (traceCharacter c X) := by
  simp only [evaluateTrace, AlgHom.comp_apply, EnvelopingCharacterShift.shift_ι, map_add,
    LieEnvelopingEquiv.map_generator, AlgHom.commutes]

omit [DecidableEq I] in
private theorem evaluateTrace_surjective (c : I → ℂ) :
    Function.Surjective (evaluateTrace (n := n) c) := by
  have h : (evaluateTrace c).comp (LieEnvelopingEquiv.map inc) = AlgHom.id ℂ U𝔰 := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    change evaluateTrace c (LieEnvelopingEquiv.map inc (UniversalEnvelopingAlgebra.ι ℂ X)) =
      UniversalEnvelopingAlgebra.ι ℂ X
    rw [LieEnvelopingEquiv.map_generator, evaluateTrace_ι, harrisTracelessLieProjection_inclusion,
      traceCharacter_inclusion, map_zero, add_zero]
  exact fun z => ⟨LieEnvelopingEquiv.map inc z, AlgHom.congr_fun h z⟩

omit [DecidableEq I] in
private theorem evaluateTrace_mem_center (c : I → ℂ) (z : Subalgebra.center ℂ U𝔲) :
    evaluateTrace c z ∈ Subalgebra.center ℂ U𝔰 := by
  apply Subalgebra.mem_center_iff.mpr
  intro w
  obtain ⟨v, rfl⟩ := evaluateTrace_surjective c w
  rw [← map_mul, ← map_mul, Subalgebra.mem_center_iff.mp z.property v]

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

omit [DecidableEq I] [Fintype I] in
private theorem lift_comp_harrisTracelessLieInclusion (π : 𝔲 →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (UniversalEnvelopingAlgebra.lift ℂ π).comp (LieEnvelopingEquiv.map inc) =
      UniversalEnvelopingAlgebra.lift ℂ (π.comp inc) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change UniversalEnvelopingAlgebra.lift ℂ π
      (LieEnvelopingEquiv.map inc (UniversalEnvelopingAlgebra.ι ℂ X)) =
    UniversalEnvelopingAlgebra.lift ℂ (π.comp inc) (UniversalEnvelopingAlgebra.ι ℂ X)
  simp only [LieEnvelopingEquiv.map_generator, UniversalEnvelopingAlgebra.lift_ι_apply,
    LieHom.comp_apply]

private theorem lift_eq_evaluateTrace (π : 𝔲 →ₗ⁅ℂ⁆ Module.End ℂ V) {c : I → ℂ}
    (hπ : ∀ i, π (harrisScalarLieDirection i) = c i • 1) :
    UniversalEnvelopingAlgebra.lift ℂ π =
      (UniversalEnvelopingAlgebra.lift ℂ (π.comp inc)).comp (evaluateTrace c) := by
  apply UniversalEnvelopingAlgebra.hom_ext
  apply LieHom.ext
  intro X
  change UniversalEnvelopingAlgebra.lift ℂ π (UniversalEnvelopingAlgebra.ι ℂ X) =
    UniversalEnvelopingAlgebra.lift ℂ (π.comp inc) (evaluateTrace c (UniversalEnvelopingAlgebra.ι ℂ X))
  rw [evaluateTrace_ι, map_add, AlgHom.commutes, UniversalEnvelopingAlgebra.lift_ι_apply,
    UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, Algebra.algebraMap_eq_smul_one]
  have h := congrArg π (sub_traceless X)
  have he : π X - π (inc (proj X)) = traceCharacter c X • 1 := by
    simpa only [map_sub, map_sum, map_smul, hπ, smul_smul, smul_eq_mul,
      ← Finset.sum_smul, traceCharacter, LinearMap.coe_mk, AddHom.coe_mk] using h
  exact (sub_eq_iff_eq_add.mp he).trans (add_comm _ _)

/-- Matching infinitesimal characters on the Harris matrix Lie algebra is equivalent to
matching the scalar at each identity direction and the character on the traceless part. -/
theorem hasCommonInfinitesimalCharacter_iff_harrisTraceless
    (π : 𝔲 →ₗ⁅ℂ⁆ Module.End ℂ V) (π' : 𝔲 →ₗ⁅ℂ⁆ Module.End ℂ W) :
    HasCommonInfinitesimalCharacter π π' ↔
      (∀ i, ∃ c : ℂ, π (harrisScalarLieDirection i) = c • 1 ∧
        π' (harrisScalarLieDirection i) = c • 1) ∧
      HasCommonInfinitesimalCharacter (π.comp inc) (π'.comp inc) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, fun z => ?_⟩
    · simpa only [UniversalEnvelopingAlgebra.lift_ι_apply] using
        h ⟨_, harrisScalarLieDirection_mem_center i⟩
    · let j := LieEnvelopingEquiv.centerMapOfComplement inc proj fun X Y =>
        complement_lie X (inc Y)
      obtain ⟨c, hπ, hπ'⟩ := h (j z)
      exact ⟨c, (AlgHom.congr_fun (lift_comp_harrisTracelessLieInclusion π) z.val).symm.trans hπ,
        (AlgHom.congr_fun (lift_comp_harrisTracelessLieInclusion π') z.val).symm.trans hπ'⟩
  · rintro ⟨hs, h⟩ z
    choose c hc using hs
    obtain ⟨s, hs, hs'⟩ := h ⟨_, evaluateTrace_mem_center c z⟩
    exact ⟨s, (AlgHom.congr_fun (lift_eq_evaluateTrace π fun i => (hc i).1) z.val).trans hs,
      (AlgHom.congr_fun (lift_eq_evaluateTrace π' fun i => (hc i).2) z.val).trans hs'⟩

/-- Extend a traceless Lie action by the specified scalars of the place identities. -/
def extendHarrisTracelessLieAction (c : I → ℂ) (ξ : 𝔰 →ₗ⁅ℂ⁆ Module.End ℂ V) :
    𝔲 →ₗ⁅ℂ⁆ Module.End ℂ V :=
  (UniversalEnvelopingAlgebra.lift ℂ (ξ.comp proj)).toLieHom.comp
    (EnvelopingCharacterShift.shiftLie (traceCharacter c) (traceCharacter_lie c))

omit [DecidableEq I] in
theorem extendHarrisTracelessLieAction_apply (c : I → ℂ) (ξ : 𝔰 →ₗ⁅ℂ⁆ Module.End ℂ V) (X : 𝔲) :
    extendHarrisTracelessLieAction c ξ X =
      ξ (proj X) + (∑ i, ((X.matrices i).trace / (n : ℂ)) * c i) • 1 := by
  change UniversalEnvelopingAlgebra.lift ℂ (ξ.comp proj)
    (UniversalEnvelopingAlgebra.ι ℂ X + algebraMap ℂ U𝔲 (traceCharacter c X)) = _
  rw [map_add, UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply, AlgHom.commutes,
    Algebra.algebraMap_eq_smul_one]
  rfl

omit [DecidableEq I] in
@[simp] theorem extendHarrisTracelessLieAction_inclusion (c : I → ℂ)
    (ξ : 𝔰 →ₗ⁅ℂ⁆ Module.End ℂ V) (X : 𝔰) :
    extendHarrisTracelessLieAction c ξ (inc X) = ξ X := by
  rw [extendHarrisTracelessLieAction_apply, harrisTracelessLieProjection_inclusion]
  change ξ X + traceCharacter c (inc X) • 1 = ξ X
  rw [traceCharacter_inclusion, zero_smul, add_zero]

@[simp] theorem extendHarrisTracelessLieAction_scalar (hn : 0 < n) (c : I → ℂ)
    (ξ : 𝔰 →ₗ⁅ℂ⁆ Module.End ℂ V) (i : I) :
    extendHarrisTracelessLieAction c ξ (harrisScalarLieDirection i) = c i • 1 := by
  have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hp : proj (harrisScalarLieDirection i) = 0 := by
    funext j
    apply Subtype.ext
    change (slProjection ℂ (Fin n) (Pi.single (M := fun _ => Mat) i 1 j) : Mat) = 0
    rw [val_slProjection, Fintype.card_fin]
    by_cases h : j = i
    · subst j
      rw [Pi.single_eq_same, Matrix.trace_one, Fintype.card_fin, div_self hnC, one_smul, sub_self]
    · rw [Pi.single_eq_of_ne h, Matrix.trace_zero, zero_div, zero_smul, sub_zero]
  have hs : traceCharacter c (harrisScalarLieDirection (n := n) i) = c i := by
    change ∑ j, ((Pi.single (M := fun _ => Mat) i 1 j).trace / (n : ℂ)) * c j = c i
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, Matrix.trace_one, Fintype.card_fin, div_self hnC, one_mul]
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, Matrix.trace_zero, zero_div, zero_mul]
    · simp
  rw [extendHarrisTracelessLieAction_apply, hp, map_zero, zero_add]
  change traceCharacter c (harrisScalarLieDirection (n := n) i) • 1 = c i • 1
  rw [hs]

/-- For a fixed scalar action, comparing infinitesimal characters with a traceless extension
is equivalent to comparing on the traceless product. -/
theorem hasCommonInfinitesimalCharacter_extendHarrisTracelessLieAction_iff
    (hn : 0 < n) (c : I → ℂ) (π : 𝔲 →ₗ⁅ℂ⁆ Module.End ℂ V)
    (ξ : 𝔰 →ₗ⁅ℂ⁆ Module.End ℂ W)
    (hc : ∀ i, π (harrisScalarLieDirection i) = c i • 1) :
    HasCommonInfinitesimalCharacter π (extendHarrisTracelessLieAction c ξ) ↔
      HasCommonInfinitesimalCharacter (π.comp inc) ξ := by
  rw [hasCommonInfinitesimalCharacter_iff_harrisTraceless]
  have hξ : (extendHarrisTracelessLieAction c ξ).comp inc = ξ :=
    LieHom.ext (extendHarrisTracelessLieAction_inclusion c ξ)
  rw [hξ]
  exact and_iff_right fun i => ⟨c i, hc i, extendHarrisTracelessLieAction_scalar hn c ξ i⟩

end Langlands.Shimura.KottwitzReal
