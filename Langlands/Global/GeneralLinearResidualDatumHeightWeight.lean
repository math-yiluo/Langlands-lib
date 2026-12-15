import Langlands.Global.AdelicBlockTwistedHecke
import Langlands.Global.GeneralLinearResidualHeightHeckeProfile
import Langlands.Automorphic.GeneralLinearCuspidalDatumHeightRegularity
import Langlands.Global.Factors.CuspidalPairEisensteinOneplace

/-! # The unramified characters of linear height weights -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual
open AdelicBlockParabolic AdelicBlockDeterminantCharacter PrimitiveAdelicHeight
open CompletionPadic CuspidalPairEisenstein.Oneplace FiniteParametrizedBlockInduction
open Langlands.Automorphic.DiscreteHeckeIsolation Langlands.GeneralLinear Langlands.Unramified

variable {F : Type} [Field F] [NumberField F] {a b m : ℕ} (d : Fin b → ℕ)
  (hd : ∑ i, (d i + 1) = a + 1) (v : FinitePlace F)
local notation "N" => (a + 1)
local notation "B" => cuspidalDatumShape d hd
local notation "R" => FiniteCompletion F v
set_option quotPrecheck false
local notation "D" => (padicField v).canonicalTopologicalData
local notation "ι" => adelicAt F N v
local notation "V" => EuclideanSpace ℝ (Fin m)

/-- The height on a locally inserted parabolic element is the vector of
logarithms of its local determinant norms. -/
theorem cuspidalDatumHeight_insert (p : (B).parabolic R) (j : Fin b) :
    cuspidalDatumHeight d hd (ι p.val) j =
      Real.log (((D).determinantNorm _ ((B).leviProjection R p j) : NNReal) : ℝ) := by
  let t := AdelicBlockParabolic.ofFinite F B (localParabolicInclusion F B v p)
  have he : (B).leviProjection (Adeles F) t =
      leviPair F B 1 (localLeviInclusion F B v ((B).leviProjection R p)) := by
    change (B).leviProjection (Adeles F)
      (AdelicBlockParabolic.pair F B 1 (localParabolicInclusion F B v p)) = _
    rw [leviProjection_pair, map_one, leviProjection_localParabolicInclusion]
  change cuspidalDatumHeight d hd t.val j = _
  rw [← mul_one t.val, cuspidalDatumHeight_of_mul d hd t 1 (one_mem _), parabolicHeight, he]
  exact congrArg Real.log (determinantNorm_localInclusion _ v ((B).leviProjection R p j))

variable (H : (Fin b → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (z : Fin m → ℂ)

/-- Displacement in Mellin coordinates for a single step in a block. -/
def datumBlockDisplacement (j : Fin b) : V :=
  Real.log ((D).residueCardinality : ℝ) • H (Pi.single j 1)

/-- The character parameter at a uniformizer in each block. -/
def datumBlockPhase (j : Fin b) : ℂˣ :=
  Units.mk0 (heightHeckePhase z (datumBlockDisplacement v H j)) (Complex.exp_ne_zero _)

private theorem determinantCharacter_phase (j : Fin b) (n : ℕ) (g : FiniteLocalGL F n v) :
    ((D).determinantUnramifiedCharacter n (datumBlockPhase v H z j) g : ℂ) =
      heightHeckePhase z (-(Real.log (((D).determinantNorm _ g : NNReal) : ℝ)) • H (Pi.single j 1)) := by
  let x := GeneralLinear.determinant g
  have he : (((D).determinantNorm _ g : NNReal) : ℝ) = (D).normalizedAbs x := rfl
  rw [he, (D).normalizedAbs_of_ne_zero x.ne_zero, Real.log_zpow,
    (D).determinantUnramifiedCharacter_apply, Units.val_zpow_eq_zpow_val]
  simp only [datumBlockPhase, Units.val_mk0, heightHeckePhase, datumBlockDisplacement,
    PiLp.smul_apply, smul_eq_mul, ← Complex.exp_int_mul]
  congr 1
  rw [mul_neg, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  push_cast
  dsimp only [x]
  ring

/-- Evaluate the exponential of a complex linear combination of the real height coordinates. -/
def datumHeightWeight (g : AdelicGL F N) : ℂ :=
  heightHeckePhase z (-H (cuspidalDatumHeight d hd g))

theorem isBlockHeckeWeight_datumHeightWeight :
    IsBlockHeckeWeight d hd v (datumBlockPhase v H z) (datumHeightWeight d hd H z) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k g
    have hk : k.val ∈ (FiniteAdelicGL.localIntegral F N v).toSubgroup := by
      rw [FiniteAdelicGL.localIntegral_eq_sphericalSubgroup F v a]
      exact k.property
    unfold datumHeightWeight
    rw [cuspidalDatumHeight_mul_standardCompact d hd g _ (adelicAt_mem_standardCompact v hk)]
  · intro p g
    have hp : cuspidalDatumHeight d hd p.val = parabolicHeight d hd p := by
      simpa only [mul_one] using cuspidalDatumHeight_of_mul d hd p 1 (one_mem _)
    unfold datumHeightWeight
    rw [cuspidalDatumHeight_parabolic_mul, hp, map_add, neg_add, heightHeckePhase_add]
  · intro p
    let y := cuspidalDatumHeight d hd (ι p.val)
    have he : -H y = ∑ j : Fin b, (-y j) • H (Pi.single j 1) := by
      conv_lhs => rw [← (Pi.basisFun ℝ (Fin b)).sum_repr y]
      simp [map_sum, map_smul]
    change heightHeckePhase z (-H y) =
      ((∏ j : Fin b, (D).determinantUnramifiedCharacter (d j + 1) (datumBlockPhase v H z j)
        ((B).leviProjection R p j) : ℂˣ) : ℂ)
    rw [he, heightHeckePhase_sum, Units.coe_prod]
    apply Finset.prod_congr rfl
    intro j _
    rw [determinantCharacter_phase]
    exact congrArg (fun r : ℝ => heightHeckePhase z (-r • H (Pi.single j 1)))
      (cuspidalDatumHeight_insert d hd v p j)

end Langlands.Global.GeneralLinearResidual
