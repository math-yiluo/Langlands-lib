import Langlands.Global.AdelicBlockCoefficientTensor
import Langlands.Global.AdelicBlockScalarSectionActions
import Langlands.Global.FiniteParametrizedBlockRestriction
import Langlands.Global.Factors.CuspidalPairEisensteinOneplaceLaw

/-! # Local tensor slices of realized adelic block sections -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

namespace Langlands.Global.AdelicBlockScalarSections
open Langlands.Automorphic Langlands.GeneralLinear AdelicBlockParabolic
open AdelicBlockDeterminantCharacter PrimitiveAdelicHeight FiniteParametrizedBlockInduction
open CuspidalPairEisenstein.Oneplace CompletionPadic
open scoped TensorProduct

universe u
variable (F : Type u) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)
  (S : ∀ i : Fin B.length, OperatorRealization F (B.size i)) (v : FinitePlace F)

private local instance (t : ℕ) : AddCommGroup (RationalInvariantFunctions F t) := Submodule.addCommGroup _
private local instance (t : ℕ) : AddCommGroup (ContinuousRationalFunctions F t) := Submodule.addCommGroup _
private local instance (t : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F t) :=
  Submodule.addCommGroup _
private local instance (t : ℕ) : AddCommGroup (AutomorphicForms F t) := Submodule.addCommGroup _
private local instance (t : ℕ) : AddCommGroup (StableAutomorphicFunctions F t) := Submodule.addCommGroup _
private local instance {t : ℕ} (T : OperatorRealization F t) : AddCommGroup T.Space :=
  Submodule.addCommGroup _

local notation "K" => standardCompact F n
local notation "L" => FiniteLocalGL F n v
local notation "R" => FiniteCompletion F v
local notation "ι" => adelicAt F n v

/-- Factor out a single local argument on the right of a parabolic–compact product. -/
theorem exists_parabolic_compact_local (g : AdelicGL F n) :
    ∃ (p : Full F B) (k : K) (x : L), comp F n v k.val = 1 ∧ g = p.val * k.val * ι x := by
  obtain ⟨p, k, rfl⟩ := exists_parabolic_mul_standardCompact F B g
  let x := comp F n v k.val
  have hx : ι x ∈ K := adelicAt_mem_standardCompact v
    (comp_mem_localIntegral_of_mem_standardCompact v k.property)
  refine ⟨p, ⟨k.val * (ι x)⁻¹, mul_mem k.property (inv_mem hx)⟩, x, ?_, ?_⟩
  · change comp F n v (k.val * (ι x)⁻¹) = 1
    rw [map_mul, map_inv, comp_adelicAt]
    exact mul_inv_cancel _
  · change p.val * k.val = p.val * (k.val * (ι x)⁻¹) * ι x
    rw [mul_assoc, inv_mul_cancel_right]

variable (φ : RealizedSections F B S) (k : standardCompact F n)

/-- Undo the coefficient evaluation on the compact slice of a finite translate. -/
def localTensorSlice (x : L) : (⨂[ℂ] i, (S i).Space) :=
  let ψ := RealizedSections.finiteAction F B S (FiniteAdelicGL.localInclusion F n v x) φ
  (coefficientEquiv F B S).symm ⟨normalizedSlice F B ψ.val k, ψ.property.2 k⟩

theorem coefficientEvaluation_localTensorSlice (x : L) :
    coefficientEvaluation F B S (localTensorSlice F B S v φ k x) =
      normalizedSlice F B (fun g => φ.val (g * ι x)) k := by
  let ψ := RealizedSections.finiteAction F B S (FiniteAdelicGL.localInclusion F n v x) φ
  exact congrArg Subtype.val ((coefficientEquiv F B S).apply_symm_apply
    ⟨normalizedSlice F B ψ.val k, ψ.property.2 k⟩)

/-- Pair the tensor with the Levi argument and restore the half modulus. -/
def parabolicTensorEvaluation (p : Full F B) : (⨂[ℂ] i, (S i).Space) →ₗ[ℂ] ℂ :=
  (parabolicHalfCharacter F B p : ℂ) •
    ((LinearMap.proj (B.leviProjection (Adeles F) p)).comp (coefficientEvaluation F B S))

theorem parabolicTensorEvaluation_localTensorSlice (p : Full F B) (x : L) :
    parabolicTensorEvaluation F B S p (localTensorSlice F B S v φ k x) =
      φ.val (p.val * k.val * ι x) := by
  change (parabolicHalfCharacter F B p : ℂ) *
    coefficientEvaluation F B S (localTensorSlice F B S v φ k x) (B.leviProjection (Adeles F) p) = _
  rw [coefficientEvaluation_localTensorSlice]
  exact (scalarSection_apply_mul F B (coefficientValues F B S)
    (RealizedSections.finiteAction F B S (FiniteAdelicGL.localInclusion F n v x) φ) p k).symm

theorem localTensorSlice_mul (h : L) (hh : ∀ g, φ.val (g * ι h) = φ.val g) (x : L) :
    localTensorSlice F B S v φ k (x * h) = localTensorSlice F B S v φ k x := by
  apply coefficientEvaluation_injective F B S
  rw [coefficientEvaluation_localTensorSlice, coefficientEvaluation_localTensorSlice]
  simp only [adelicAt_mul, ← mul_assoc, hh]

private theorem leviProjection_insert (p : B.parabolic R) :
    B.leviProjection (Adeles F) (AdelicBlockParabolic.ofFinite F B (localParabolicInclusion F B v p)) =
      leviPair F B 1 (localLeviInclusion F B v (B.leviProjection R p)) := by
  change B.leviProjection (Adeles F) (AdelicBlockParabolic.pair F B 1 (localParabolicInclusion F B v p)) = _
  rw [leviProjection_pair, map_one, leviProjection_localParabolicInclusion]

/-- If the compact argument is trivial at the chosen place, the tensor slice
has precisely the normalized local parabolic covariance. -/
theorem localTensorSlice_covariant (hk : comp F n v k.val = 1) (p : B.parabolic R) (x : L) :
    localTensorSlice F B S v φ k (p.val * x) =
      ((padicField v).canonicalTopologicalData.parabolicHalfModulus B p : ℂ) •
        B.blockTensor (fun i => (S i).localRepresentation v) (B.leviProjection R p)
          (localTensorSlice F B S v φ k x) := by
  let a := AdelicBlockParabolic.ofFinite F B (localParabolicInclusion F B v p)
  let d := localLeviInclusion F B v (B.leviProjection R p)
  let ψ := RealizedSections.finiteAction F B S (FiniteAdelicGL.localInclusion F n v x) φ
  apply coefficientEvaluation_injective F B S
  rw [coefficientEvaluation_localTensorSlice, map_smul]
  funext m
  change normalizedSlice F B (fun g => φ.val (g * ι (p.val * x))) k m =
    _ * coefficientEvaluation F B S (PiTensorProduct.map (fun i => (S i).finiteRepresentation (d i))
      (localTensorSlice F B S v φ k x)) m
  rw [coefficientEvaluation_finite, coefficientEvaluation_localTensorSlice,
    ← finiteHalfCharacter_local F B v p]
  have he : (fun g => φ.val (g * ι (p.val * x))) = fun g => ψ.val (g * ι p.val) := by
    funext g
    rw [adelicAt_mul, ← mul_assoc]
    rfl
  rw [he, normalizedSlice_rightTranslate F B ψ (ι p.val) k k a
    (commute_adelicAt v hk p.val).eq m]
  dsimp only [a]
  rw [leviProjection_insert]
  rfl

end Langlands.Global.AdelicBlockScalarSections
