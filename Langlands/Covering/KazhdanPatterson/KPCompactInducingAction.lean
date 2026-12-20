import Langlands.Analysis.CompactInductionAction
import Langlands.Covering.KazhdanPatterson.KPCompactFibreSmoothing

/-! # Continuous inducing actions for imaginary KP block parameters -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
open scoped Classical NNReal
open MeasureTheory NumberField Topology

namespace Langlands.KazhdanPatterson
open Langlands.GeneralLinear Langlands.Global Langlands.Analysis
open AdelicBlockDeterminantCharacter

variable (K : Type*) [Field K] [NumberField K] {n : ℕ} (B : BlockShape n)

local notation "G" => InfiniteAdelicGL K n
local notation "Q" => B.parabolic (InfiniteAdeles K)
local notation "L" => standardInfiniteCompact K n
local notation "A" => Fin B.length → ℝ
local notation "Y" => MonoidHom.ker (kpInfiniteBlockHeight K B)

theorem kpInfiniteInducingScalar_ker (a : A) (z : Y) :
    kpInfiniteInducingScalar K B a z.val = 1 := by
  have h : (kpInfiniteBlockHeight K B z.val).toAdd = 0 := congrArg Multiplicative.toAdd z.property
  have hd (i : Fin B.length) : kpSplitLog (infiniteBlockDeterminantNorm K B i
      (B.leviProjection (InfiniteAdeles K) z.val)) = 0 :=
    congrArg (fun x : EuclideanSpace ℝ (Fin B.length) => x i) h
  simp [kpInfiniteInducingScalar, kpInfiniteBlockModulus_ker, hd]

/-- The imaginary determinant twist times the positive half-modulus. -/
def kpInfiniteInducingCharacter (a : A) : Q →ₜ* ℂ where
  toFun := kpInfiniteInducingScalar K B a
  map_one' := kpInfiniteInducingScalar_ker K B a 1
  map_mul' p q := by
    simp only [kpInfiniteInducingScalar, map_mul, kpSplitLog_mul, add_mul, Complex.ofReal_add,
      Complex.exp_add, Finset.prod_mul_distrib, Units.val_mul, NNReal.coe_mul,
      Real.sqrt_mul (NNReal.coe_nonneg _), Complex.ofReal_mul]
    ring
  continuous_toFun := by
    apply Continuous.mul
    · refine continuous_finsetProd _ (fun i _ => Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp ?_).mul continuous_const))
      exact (kpSplitLog.continuous.comp ((infiniteBlockDeterminantNorm K B i).continuous.comp
        (B.leviProjectionContinuous (InfiniteAdeles K)).continuous)).mul continuous_const
    · exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp
        (NNReal.continuous_coe.comp (Units.continuous_val.comp (kpInfiniteBlockModulus K B).continuous)))

theorem kpInfiniteInducingScalar_norm_sq (a : A) (p : Q) :
    ‖kpInfiniteInducingScalar K B a p‖ ^ 2 = ((kpInfiniteBlockModulus K B p : ℝ≥0) : ℝ) := by
  simp only [kpInfiniteInducingScalar, norm_mul, norm_prod, Complex.norm_exp_ofReal_mul_I,
    Finset.prod_const_one, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (NNReal.coe_nonneg _)]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  (ρ : B.parabolic (InfiniteAdeles K) →* F →L[ℂ] F)

/-- The inducing action on the parabolic at imaginary parameter `a`. -/
def kpInfiniteInducingAction (a : A) : ContRepresentation ℂ Q F :=
  .ofMonoidHom {
    toFun p := kpInfiniteInducingCharacter K B a p • ρ p
    map_one' := by simp
    map_mul' := by
      intro p q
      rw [map_mul, map_mul, smul_mul_assoc, mul_smul_comm, mul_smul] }

theorem continuous_kpInfiniteInducingAction (hc : Continuous fun x : Q × F => ρ x.1 x.2) (a : A) :
    Continuous fun x : Q × F => kpInfiniteInducingAction K B ρ a x.1 x.2 :=
  ((kpInfiniteInducingCharacter K B a).continuous.comp continuous_fst).smul hc

theorem kpInfiniteInducingAction_norm_sq (hn : ∀ p w, ‖ρ p w‖ = ‖w‖) (a : A) (p : Q) (v : F) :
    ‖kpInfiniteInducingAction K B ρ a p v‖ ^ 2 = ((kpInfiniteBlockModulus K B p : ℝ≥0) : ℝ) * ‖v‖ ^ 2 := by
  change ‖kpInfiniteInducingScalar K B a p • ρ p v‖ ^ 2 = _
  rw [norm_smul, hn, mul_pow, kpInfiniteInducingScalar_norm_sq]

/-- The action shared by all imaginary parameters on the compact intersection. -/
def kpBlockCompactAction : ContRepresentation ℂ (Q ⊓ L : Subgroup G) F :=
  .ofMonoidHom (ρ.comp (Subgroup.inclusion inf_le_left))

theorem kpBlockCompactAction_agrees (a : A) (m : (Q ⊓ L : Subgroup G)) :
    kpBlockCompactAction K B ρ m =
      kpInfiniteInducingAction K B ρ a (Subgroup.inclusion inf_le_left m) := by
  have hc : IsCompact ((Q ⊓ L : Subgroup G) : Set G) :=
    (isCompact_standardInfiniteCompact K n).inter_left (B.isClosed_parabolic _)
  let : CompactSpace (Q ⊓ L : Subgroup G) := isCompact_iff_compactSpace.mp hc
  let j : (Q ⊓ L : Subgroup G) →* Q := Subgroup.inclusion inf_le_left
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  change ρ (j m) = kpInfiniteInducingScalar K B a (j m) • ρ (j m)
  have he := kpInfiniteInducingScalar_ker K B a (kpCompactBlockInclusion K B j hj m)
  change kpInfiniteInducingScalar K B a (j m) = 1 at he
  rw [he, one_smul]

end Langlands.KazhdanPatterson
