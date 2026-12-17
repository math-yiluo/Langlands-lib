import Langlands.Global.GeneralLinearResidualDatumAdjacentClearing
import Langlands.Global.AdelicParabolicSliceAutomorphyReduction
import Langlands.Global.AdelicIntertwiningLeviRestriction
import Langlands.Global.AdelicIntertwiningStabilizerModulusProof
import Langlands.Global.AdelicIntertwiningLeftInvariance

/-! # Reduction of block permutation values to compact points -/
noncomputable section
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000
namespace Langlands.Global.GeneralLinearResidual
open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearGroupPoints
open GeneralLinearStandardFamily StandardParabolicFamily
open AdelicBlockEisensteinGeometry
open Langlands.Automorphic.GroupSchemeFunctions

open Langlands.GeneralLinear (BlockShape)
variable (F : Type) [Field F] [NumberField F] {n : ℕ} (B : BlockShape n)
local notation "fam" => family F n
local notation "J" => blockIndex F n B
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin n) 𝕜
private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin n) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin n) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin n) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
local notation "Ad" => AdelicGroupPoints F G
local notation "K₀" => standardCompactPoints F n
local notation "M₀" => AdelicGroupPoints F (StandardParabolicFamily.M (fam) J)
local notation "U₀" => parabolicUnipotentImage F (StandardParabolicFamily.p (fam) J) (StandardParabolicFamily.iU (fam) J)
local notation "ι" => AdelicGroupPoints.map F (StandardParabolicFamily.M (fam) J) G (StandardParabolicFamily.l (fam) J ≫ StandardParabolicFamily.p (fam) J)

/-- Translate the input on the left by the source Levi element. -/
def datumLeviTranslate (m : M₀) (v : Ad → ℂ) : Ad → ℂ := fun g => v (ι m * g)

theorem datumLeviTranslate_regular {v : Ad → ℂ} (hv : v ∈ datumAutomorphicSpace F B) (m : M₀) :
    Continuous (datumLeviTranslate F B m v) ∧ IsLeftInvariantUnder F G U₀ (datumLeviTranslate F B m v) := by
  refine ⟨hv.2.1.1.comp (continuous_const.mul continuous_id), ?_⟩
  rintro _ ⟨u, rfl⟩ g
  obtain ⟨u', hu'⟩ := ParabolicSliceAutomorphy.exists_levi_mul_radical_eq m u
  unfold datumLeviTranslate
  change v (ι m * (AdelicGroupPoints.map F ((fam).U J) G ((fam).iU J ≫ (fam).p J) u * g)) = _
  rw [← mul_assoc, hu', mul_assoc]
  exact hv.1 _ (Subgroup.mem_sup_left (show _ ∈ U₀ from ⟨u', rfl⟩)) _

variable (w : Equiv.Perm (Fin B.length))
local notation "T" => B.permute w.symm
local notation "I'" => blockIndex F n T

/-- The scalar relating the two values is independent of the parameter.
The identity holds for the actual integrals with their specified measures. -/
theorem exists_datumPermutationOperator_compact {v : Ad → ℂ} (hv : v ∈ datumAutomorphicSpace F B)
    (p : Ad) : ∃ (m : M₀) (k : K₀) (c : ℂ), c ≠ 0 ∧ ∀ s : Fin B.length → ℂ,
      datumPermutationOperator F B w v s p =
        c * datumPermutationOperator F B w (datumLeviTranslate F B m v) s k.val := by
  let hK := isIwasawaCompact_p F n J
  let hK' := isIwasawaCompact_p F n I'
  obtain ⟨u, x, k, hp⟩ := ParabolicSliceAutomorphy.exists_radical_levi_compact (fam) I' hK' p
  let e := datumBlockConjugation F B w
  let m := AdelicGroupPoints.map F ((fam).M I') ((fam).M J) e x
  let a := parameterPower F ((fam).P J) (-halfModulusParameter F ((fam).P J))
    (AdelicGroupPoints.map F ((fam).M I') ((fam).P J) (e ≫ (fam).l J) x)
  let b := parameterPower F ((fam).P I') (-halfModulusParameter F ((fam).P I'))
    (AdelicGroupPoints.map F ((fam).M I') ((fam).P I') ((fam).l I') x)
  have ha : a ≠ 0 := parameterPower_ne_zero _ _
  have hb : b ≠ 0 := parameterPower_ne_zero _ _
  refine ⟨m, k, b⁻¹ * a, mul_ne_zero (inv_ne_zero hb) ha, fun s => ?_⟩
  let lam := datumBlockParameter F B s
  have hU := (fam).isUnipotentRadical J
  have hV := (fam).isUnipotentRadical I'
  have hw := datumBlockConjugation_spec F B w
  have hinv := hK.intertwiningOperator_leftInvariant ((fam).iU J) ((fam).iU I')
    (datumBlockRetraction F T) hK' hU hV hv.1 lam hw ((fam).isCompatible J).levi
  have hrad : IsLeftInvariantUnder F G U₀ v := fun y hy => hv.1 y (Subgroup.mem_sup_left hy)
  let : Smooth ((fam).U I').X.hom := hV.1.smooth
  let : LocallyOfFiniteType ((fam).U I').X.hom := inferInstance
  have he := hK.intertwiningOperator_levi_mul hK' intertwiningStabilizerModulus
    (fam).connectedReductive ((fam).isCompatible J).parabolic hU ((fam).isCompatible J).levi
    ((fam).isCompatible I').parabolic hV ((fam).isCompatible I').levi hw
    (datumBlockRetraction_spec F T) hv.2.1.1 hrad lam x k.val
  have hι : ι m = AdelicGroupPoints.map F ((fam).P J) G ((fam).p J)
      (AdelicGroupPoints.map F ((fam).M I') ((fam).P J) (e ≫ (fam).l J) x) := by
    rw [map_comp_apply_of_hom, map_comp_apply_of_hom]
  rw [hp]
  refine (hinv _ (Subgroup.mem_sup_left (show _ ∈ parabolicUnipotentImage F ((fam).p I')
      ((fam).iU I') from ⟨u, rfl⟩)) _).trans ?_
  apply mul_left_cancel₀ hb
  rw [mul_assoc b⁻¹, ← mul_assoc b, mul_inv_cancel₀ hb, one_mul]
  unfold datumLeviTranslate
  rw [map_comp_apply_of_hom, hι]
  rw [mul_assoc] at he
  exact he

theorem HasPairClearing.const_mul {r : ℂ → ℂ} {cond : Prop} (hr : HasPairClearing r cond)
    (c : ℂ) : HasPairClearing (fun z => c * r z) cond := by
  obtain ⟨f, hf, hg, A, he⟩ := hr
  refine ⟨fun z => c * f z, fun z hz => analyticAt_const.mul (hf z hz), ?_, A, fun z hz => ?_⟩
  · intro t
    obtain ⟨C, d, hC, h⟩ := hg t
    refine ⟨‖c‖ * C, d, mul_nonneg (norm_nonneg _) hC, fun z hz => ?_⟩
    dsimp only
    rw [norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _)
  · dsimp only
    rw [he z hz, mul_left_comm]

/-- For an automorphic input it suffices to check compact points on source
Levi translates. -/
theorem HasAdjacentValue.of_compact {v : Ad → ℂ} (hv : v ∈ datumAutomorphicSpace F B)
    {i j : Fin B.length} {cond : Prop}
    (h : ∀ (m : M₀) (k : K₀), HasAdjacentValue F B i j cond (datumLeviTranslate F B m v) k.val)
    (p : Ad) : HasAdjacentValue F B i j cond v p := by
  obtain ⟨m, k, c, _, he⟩ := exists_datumPermutationOperator_compact F B (Equiv.swap i j) hv p
  obtain ⟨r, R, hr, hR⟩ := h m k
  exact ⟨_, R, hr.const_mul c, fun s hs => (he s).trans (congrArg (c * ·) (hR s hs))⟩

end Langlands.Global.GeneralLinearResidual
