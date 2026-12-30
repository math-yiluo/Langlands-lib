import Langlands.Endoscopy.LieKernel.CartanCompactnessProof
import Langlands.Endoscopy.LieKernel.RegularLocal

import Langlands.Endoscopy.LieKernel.CartanControlledShift
import Langlands.Endoscopy.LieKernel.CartanParameters
import Langlands.Endoscopy.LieKernel.OrbitDensityBoundReduction
import Langlands.Endoscopy.LieKernel.StationaryNorm
import Langlands.Representation.Aubert.General.StandardFamilyStructure

/-! # Linear height control modulo a varying regular centralizer -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances Pointwise

universe u

namespace CartanTruncation

/-- For a fixed compact target, the translates can be bounded modulo the actual stabilizer
of the varying source over one compact neighbourhood of the given regular point. -/
theorem compact_representatives {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) {x : Space G} (hx : Regular G x) :
    ∃ V ∈ 𝓝 x, IsCompact V ∧ ∀ B : Set (Space G), IsCompact B →
      ∃ C : Set (rationalPoints G), IsCompact C ∧ ∀ y ∈ V, ∀ g : rationalPoints G,
        g⁻¹ • y ∈ B → ∃ t : torus G y, t.val * g ∈ C := by
  obtain ⟨_, _, _⟩ := CartanExponentialProof.lie_top (G := G)
  obtain ⟨U, hU, hcomp⟩ := CartanCompact.compactnessLemma G hG x hx
  obtain ⟨M, hM, hgood⟩ := RegularLocal.exists_good_nhds hG x hx
  have he := RegularLocal.eventually_conj_cartan hG x hx.1 (U ∩ M) (inter_mem hU hM)
  obtain ⟨V, hV, hsub, hVc⟩ := local_compact_nhds he
  refine ⟨V, hV, hVc, fun B hB => ?_⟩
  obtain ⟨P, hP, hP'⟩ := hcomp V hVc
  obtain ⟨Q, hQ, hQ'⟩ := hcomp B hB
  refine ⟨P * Q⁻¹, hP.mul hQ.inv, fun y hy g hg => ?_⟩
  obtain ⟨u, v, hv, ⟨hvU, hvM⟩, rfl⟩ := hsub hy
  have htor := (hgood v hv hvM).2.1
  obtain ⟨p, hp, t, ht, he₁⟩ := hP' ⟨v,hv⟩ u hvU hy
  rw [← mul_smul] at hg
  obtain ⟨q, hq, s, hs, he₂⟩ := hQ' ⟨v,hv⟩ (g⁻¹ * u) hvU hg
  have hm := (RegularLocal.sendsTorus_smul u htor (t⁻¹ * s)).mp
    ((torus G x).mul_mem ((torus G x).inv_mem ht) hs)
  refine ⟨⟨_, hm⟩, p, hp, q⁻¹, Set.inv_mem_inv.mpr hq, ?_⟩
  change p * q⁻¹ = u * (t⁻¹ * s) * u⁻¹ * g
  have he₃ : u * t⁻¹ = p := by rw [he₁, mul_inv_cancel_right]
  have he₄ : s * u⁻¹ * g = q⁻¹ := by
    have he₅ : s = q⁻¹ * (g⁻¹ * u) := by rw [he₂, inv_mul_cancel_left]
    rw [he₅]
    group
  rw [← mul_assoc u, he₃, mul_assoc p s, mul_assoc p, he₄]

end CartanTruncation

open CartanTruncation HarishChandraSchwartz Aubert.General Aubert.General.RationalPointFamily

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

/-- One fixed regular patch suffices for all compact targets. The exponent of the
height bound can be taken to be one. -/
theorem regularOrbitHeight_linear {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G)
    {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (ρ : MatrixRepresentation G n)
    {x : Space G} (hx : Regular G x) :
    ∃ V ∈ 𝓝 x, ∀ B : Set (Space G), IsCompact B →
      ∃ c : ℝ, 1 ≤ c ∧ ∀ R : ℝ, 1 ≤ R → ∀ y ∈ V, ∀ (g : rationalPoints G) (a : Fˣ),
        a⁻¹ • (g⁻¹ • y) ∈ B →
        Real.log (LocalField.residueNormalizedAbsoluteValue F (a : F)) ≤ R →
        ∃ t : torus G y, rationalHeight (F := F) ρ (t.val * g) ≤ c * R := by
  obtain ⟨V, hV, hVc, hrep⟩ := compact_representatives hG hx
  refine ⟨V, hV, fun B hB => ?_⟩
  let := Stationary.Norms.fieldNorm F
  let := Stationary.Norms.fieldProper F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  obtain ⟨_, _, _⟩ := CartanExponentialProof.lie_top (G := G)
  obtain ⟨S, i, ν, hi, hν⟩ := exists_maximalSplitTorus_genericCocharacter hG
  obtain ⟨K, hK, hcov⟩ := compact_cover hG i hi ν hν
  obtain ⟨d, w, e, he⟩ := adjoint_coordinates i hi
  let π : F := SplitTorusValuation.uniformizerUnit F
  have hp : 0 < ‖π‖ := norm_pos_iff.mpr (Units.ne_zero _)
  have hp' : ‖π‖ < 1 := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    (SplitTorusValuation.tendsto_uniformizerUnit_pow_zero F)
  let A := fun y : cocharacterLattice S => uniformizerPowers i (.ofAdd y)
  have h0 : A 0 = 1 := map_one (uniformizerPowers i)
  have hadd : ∀ y z, A (y + z) = A y * A z := by
    intro y z
    unfold A
    rw [ofAdd_add, map_mul]
  have hc : ∀ (g : rationalPoints G) (c : F) (v : Space G), g • (c • v) = c • (g • v) :=
    fun g => (RationalLie.conjugation G g).map_smul
  obtain ⟨D, C, hD, hC, hreturn⟩ := compact_return A h0 hadd w π hp hp'
    e.toContinuousLinearEquiv he hc K hK hcov (rationalHeight (F := F) ρ)
    (continuous_rationalHeight ρ) (rationalHeight_one ρ) (rationalHeight_mul_le ρ) V B hVc hB
  obtain ⟨P, hP, hP'⟩ := hrep D hD
  obtain ⟨M, hM⟩ := (hP.image (continuous_rationalHeight ρ)).bddAbove
  refine ⟨max 1 M + C, (le_max_left _ _).trans (le_add_of_nonneg_right hC), ?_⟩
  intro R hR y hy g a hg ha
  have hlog : -Real.log ‖(a : F)⁻¹‖ ≤ R := by
    rw [norm_inv, Real.log_inv, neg_neg, Stationary.Norms.field_norm]
    exact ha
  rw [Units.smul_def, Units.val_inv_eq_inv_val] at hg
  obtain ⟨p, hpD, hpg⟩ := hreturn R hR y hy g (a : F)⁻¹ hg (inv_ne_zero a.ne_zero) hlog
  obtain ⟨t, ht⟩ := hP' y hy p hpD
  refine ⟨t, ?_⟩
  have htp : rationalHeight (F := F) ρ (t.val * p) ≤ M := hM (Set.mem_image_of_mem _ ht)
  rw [add_mul]
  calc
    rationalHeight (F := F) ρ (t.val * g) =
        rationalHeight (F := F) ρ (t.val * p * (p⁻¹ * g)) := by rw [mul_assoc, mul_inv_cancel_left]
    _ ≤ _ := (rationalHeight_mul_le ρ _ _).trans (add_le_add
      (htp.trans ((le_max_right 1 M).trans (le_mul_of_one_le_right (by positivity) hR))) hpg)

/-- Polynomial height control with exponent one for a closed matrix representation. -/
theorem regularOrbitHeight : RegularOrbitHeightStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG N ρ _ x hx
  obtain ⟨V, hV, h⟩ := regularOrbitHeight_linear hG ρ hx
  refine ⟨V, hV, fun B hB => ?_⟩
  obtain ⟨c, hc, hbound⟩ := h B hB
  refine ⟨c, 1, hc, fun R hR y hy _ g a hg ha => ?_⟩
  rw [pow_one]
  exact hbound R hR y hy g a hg ha

end Langlands.Endoscopy.LieKernel
