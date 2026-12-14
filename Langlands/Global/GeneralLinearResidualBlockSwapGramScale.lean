import Langlands.Global.GeneralLinearResidualBlockSwapGramLine
import Langlands.Global.AdelicCompactHeightWavePacketGramCoordinates
import Langlands.Global.AdelicCompactHeightWavePacketRescale

/-! # Comparing the first-block line to a dual split chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints GeneralLinearStandardFamily
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry PositiveRealTorus
open Langlands.Analysis

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

section DualChart

local notation "H" => (Fin 1 → ℝ)
local notation "V" => EuclideanSpace ℝ (Fin 1)
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

variable {G₀ : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G₀.X.hom] [IsAffine G₀.X.left]
  [LocallyOfFiniteType G₀.X.hom] (ffam : StandardParabolicFamily F G₀)
  (J : StandardIndex F G₀ ffam.i ffam.ν)

set_option maxHeartbeats 1300000 in
/-- Duality with a surjective coordinate on the relative positive subgroup
produces a point with nonzero character logarithm. -/
theorem exists_relativeParabolicSplitPoint_characterLog_ne_zero
    (e : H →ₗ[ℝ] RealCharacterParameter F (ffam.P J))
    (x : relativePositiveSubgroup (F := F) (G := G₀) (M := ffam.M J) (A := ffam.A J) (ffam.l J ≫ ffam.p J) (ffam.a J) → V)
    (hx : Function.Surjective x) (hd : ffam.IsRelativeSplitDual J e x) :
    ∃ b : relativePositiveSubgroup (F := F) (G := G₀) (M := ffam.M J) (A := ffam.A J)
      (ffam.l J ≫ ffam.p J) (ffam.a J),
      characterLog F (ffam.P J) (ffam.relativeParabolicSplitPoint J b) ≠ 0 := by
  obtain ⟨b, hb⟩ := hx (WithLp.toLp 2 (1 : H))
  refine ⟨b, fun hz => ?_⟩
  have he := hd b 1
  rw [hz, map_zero, hb] at he
  have hzero : (WithLp.toLp 2 (1 : H) : V) = 0 := inner_self_eq_zero.mp he.symm
  exact one_ne_zero ((WithLp.toLp_eq_zero 2).mp hzero)

end DualChart

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "fam" => family F N
local notation "I" => GeneralLinearStandardFamily.blockIndex F N B
local notation "P" => StandardParabolicFamily.P (family F N) I
local notation "H" => (Fin 1 → ℝ)
local notation "V" => EuclideanSpace ℝ (Fin 1)
local notation "E" => blockSwapLineCoordinates F r t

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

omit [NumberField F] in
/-- The two centred block characters add to zero. -/
theorem relativeBlockParameter_add_two :
    relativeBlockParameter F B (firstBlock r t) + relativeBlockParameter F B (secondBlock r t) = 0 := by
  let u (j : Fin (B).length) := (1 : ℝ) ⊗ₜ[ℤ] blockCharacter F B j
  have hs : ∑ j, u j = u (firstBlock r t) + u (secondBlock r t) := Fin.sum_univ_two _
  have he : (((r + 1 : ℕ) : ℝ) / (N : ℕ)) + (((t + 1 : ℕ) : ℝ) / (N : ℕ)) = 1 := by
    rw [← add_div, div_eq_iff (by positivity)]
    push_cast
    ring
  change (u (firstBlock r t) - (((r + 1 : ℕ) : ℝ) / (N : ℕ)) • ∑ j, u j) +
    (u (secondBlock r t) - (((t + 1 : ℕ) : ℝ) / (N : ℕ)) • ∑ j, u j) = 0
  rw [sub_add_sub_comm, ← add_smul, he, one_smul, hs, sub_self]



set_option maxHeartbeats 800000 in
theorem blockSwapLineCoordinates_one_ne_zero_of_log
    (hb : ∃ b, characterLog F P ((fam).relativeParabolicSplitPoint I b) ≠ 0) : E 1 ≠ 0 := by
  intro h
  have h₁ : relativeBlockParameter F B (firstBlock r t) = 0 := by
    simpa [blockSwapLineCoordinates] using h
  have h₂ := relativeBlockParameter_add_two F r t
  rw [h₁, zero_add] at h₂
  obtain ⟨b, hne⟩ := hb
  have hz : characterLog F P ((fam).relativeParabolicSplitPoint I b) = 0 := by
    apply characterLog_relativeParabolicSplitPoint_eq_zero F B
    intro j
    have hj : j = firstBlock r t ∨ j = secondBlock r t := by
      have hlt : j.val < 2 := j.isLt
      rcases (show j.val = 0 ∨ j.val = 1 by omega) with h0 | h1
      · exact Or.inl (Fin.ext h0)
      · exact Or.inr (Fin.ext h1)
    rcases hj with rfl | rfl <;> simp only [h₁, h₂, map_zero, LinearMap.zero_apply]
  exact hne hz

/-- To compare a chart covering the relative parameter space with the
first-block line, it suffices to lift its value at one. -/
theorem exists_blockSwapLineCoordinates_scale
    (e : H →ₗ[ℝ] RealCharacterParameter F P)
    (hb : ∃ b, characterLog F P ((fam).relativeParabolicSplitPoint I b) ≠ 0)
    (he : ∃ u, e u = E 1) : ∃ a : ℝ, a ≠ 0 ∧ E = a • e := by
  obtain ⟨u, hu⟩ := he
  have hconst (y : H) : y = y 0 • (1 : H) := by
    funext j
    simp [Subsingleton.elim j (0 : Fin 1)]
  have he : E = u 0 • e := by
    apply LinearMap.ext
    intro y
    conv_lhs => rw [hconst y, map_smul, ← hu, hconst u, map_smul]
    rw [LinearMap.smul_apply, smul_comm, ← map_smul, ← hconst y]
  refine ⟨u 0, ?_, he⟩
  intro h
  exact blockSwapLineCoordinates_one_ne_zero_of_log F r t hb (by rw [he, h, zero_smul]; rfl)

/-- The first-block packet on the norm-one rational quotient, evaluated
on the chosen representative as in the compact Gram formula. -/
def blockSwapSourcePacket {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact ((fam).p I) K) (φ : AdelicGroupPoints F G → ℂ)
    (σ : H) (f : V → ℂ) (q : NormOneRationalQuotient F G) : ℂ :=
  hK.compactHeightWavePacket φ E σ f q.out.val

set_option maxHeartbeats 1200000 in
/-- A dual one-coordinate chart represents this same packet, with the
target shift and profile rescaled by a common nonzero factor. -/
theorem exists_blockSwapSourcePacket_chart
    (e : H →ₗ[ℝ] RealCharacterParameter F P)
    (hb : ∃ b, characterLog F P ((fam).relativeParabolicSplitPoint I b) ≠ 0)
    (he : ∃ u, e u = E 1) {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact ((fam).p I) K) (φ : AdelicGroupPoints F G → ℂ) :
    ∃ a : ℝ, a ≠ 0 ∧ E = a • e ∧
      ∀ σ : H, ∀ f : V → ℂ, ∀ q : NormOneRationalQuotient F G,
        hK.compactHeightWavePacket φ e (a • σ) (rescaleHeightProfile a f) q.out.val =
          blockSwapSourcePacket F r t hK φ σ f q := by
  obtain ⟨a, ha, heq⟩ := exists_blockSwapLineCoordinates_scale F r t e hb he
  refine ⟨a, ha, heq, fun σ f q => ?_⟩
  rw [hK.compactHeightWavePacket_rescale φ e ha, ← heq]
  rfl

end Langlands.Global.GeneralLinearResidual
