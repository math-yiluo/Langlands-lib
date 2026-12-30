import Langlands.Endoscopy.LieKernel.OrbitalTruncation
import Langlands.Endoscopy.LieKernel.CartanCountingProof
import Langlands.Endoscopy.LieKernel.CartanCompactnessProof
import Langlands.Endoscopy.LieKernel.RegularLocal
import Langlands.Endoscopy.LieKernel.CartanDirections
import Langlands.Endoscopy.LieKernel.CartanParameters
import Langlands.Endoscopy.LieKernel.TorusHeightBallVolumeProof

/-! # Cartan truncation for a regular semisimple Lie algebra orbit -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarishChandraSchwartz Filter _root_.Topology
open Aubert.General Aubert.General.RationalPointFamily MeasureTheory
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances Pointwise

universe u

set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]

namespace CartanTruncation

/-- Two uses of Cartan compactness allow the source to vary in an open set in
the full Lie algebra. Both compact factors may be enlarged to the same set. -/
private theorem compactness_near [CharZero F] (hG : IsConnectedReductive G) {x : Space G}
    (hx : Regular G x) :
    ∃ V : Set (Space G), x ∈ V ∧ IsOpen V ∧ ∀ B : Set (Space G), IsCompact B →
      ∃ C : Set (rationalPoints G), IsCompact C ∧ ∀ y ∈ V, ∀ g : rationalPoints G,
        g⁻¹ • y ∈ B → ∃ p ∈ C, ∃ q ∈ C, ∃ t : torus G x, g = p * t.val * q := by
  obtain ⟨_, _, _⟩ := CartanExponentialProof.lie_top (G := G)
  obtain ⟨U, hU, hcomp⟩ := CartanCompact.compactnessLemma G hG x hx
  obtain ⟨L, hL, hLx⟩ := exists_compact_mem_nhds x
  have he := RegularLocal.eventually_conj_cartan hG x hx.1 U hU
  obtain ⟨V, hsub, hV, hxV⟩ := mem_nhds_iff.mp (inter_mem hLx he)
  refine ⟨V, hxV, hV, fun B hB => ?_⟩
  obtain ⟨P, hP, hP'⟩ := hcomp L hL
  obtain ⟨Q, hQ, hQ'⟩ := hcomp B hB
  refine ⟨P ∪ Q⁻¹, hP.union hQ.inv, fun y hy g hg => ?_⟩
  obtain ⟨hyL, u, v, hv, hvU, rfl⟩ := hsub hy
  obtain ⟨p, hp, t, ht, he₁⟩ := hP' ⟨v,hv⟩ u hvU hyL
  rw [← mul_smul] at hg
  obtain ⟨q, hq, s, hs, he₂⟩ := hQ' ⟨v,hv⟩ (g⁻¹ * u) hvU hg
  refine ⟨p, Or.inl hp, q⁻¹, Or.inr (Set.inv_mem_inv.mpr hq),
    ⟨t * s⁻¹, (torus G x).mul_mem ht ((torus G x).inv_mem hs)⟩, ?_⟩
  change g = p * (t * s⁻¹) * q⁻¹
  rw [← mul_assoc, he₁.symm, mul_assoc, ← mul_inv_rev, ← he₂]
  group

private theorem height_open {N : ℕ} [Nonempty (Fin N)]
    (ρ : MatrixRepresentation G (Fin N)) (r : ℝ) :
    IsOpen {g : rationalPoints G | rationalHeight (F := F) ρ g ≤ r} := by
  refine isOpen_iff_mem_nhds.mpr fun g hg => ?_
  have ht : Tendsto (fun y => y * g⁻¹) (𝓝 g) (𝓝 1) :=
    (continuous_id.mul continuous_const).tendsto' g 1 (mul_inv_cancel g)
  filter_upwards [ht ((isOpen_rationalHeightSubgroup ρ).mem_nhds
    (rationalHeightSubgroup ρ).one_mem)] with y hy
  have he := rationalHeight_mul_mul ρ hy (rationalHeightSubgroup ρ).one_mem g
  change rationalHeight ρ (y * g⁻¹ * g * 1) = _ at he
  rw [mul_one, inv_mul_cancel_right] at he
  exact he.le.trans hg

private theorem parameters (hG : IsConnectedReductive G)
    {S : CommGroupScheme (Spec (CommRingCat.of F))} (i : S.toGrp ⟶ G)
    (hi : IsMaximalSplitTorus i) (ν : cocharacterLattice S) (hν : IsGenericCocharacter i ν)
    (x : Space G) (U V : Set (Space G)) (hU : IsCompact U) (hUV : U ⊆ V) (hV : IsOpen V)
    (hprop : ∀ B : Set (Space G), IsCompact B →
      ∃ C : Set (rationalPoints G), IsCompact C ∧ ∀ y ∈ V, ∀ g : rationalPoints G,
        g⁻¹ • y ∈ B → ∃ p ∈ C, ∃ q ∈ C, ∃ t : torus G x, g = p * t.val * q)
    (a : F) (ha : a ≠ 0) (B : Set (Space G)) (hB : IsCompact B) :
    ∃ (d : ℕ) (w : Fin d → cocharacterLattice S →+ ℤ) (b : ℕ) (R W : Set (rationalPoints G)),
      IsCompact R ∧ IsCompact W ∧ ∀ n : ℕ, ∀ g : rationalPoints G,
        (∃ y ∈ U, a ^ n • (g⁻¹ • y) ∈ B) → ∃ u ∈ R, ∃ v ∈ R, ∃ y : cocharacterLattice S,
          g = u * uniformizerPowers i (.ofAdd y) * v ∧
          ∀ z, (∀ j, w j y ≤ ↑(b * (n + 1)) → w j z ≤ 0) →
            ∃ p ∈ W, ∃ q ∈ W, ∃ t : torus G x, uniformizerPowers i (.ofAdd z) = p * t.val * q := by
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_complete F
  have : ProperSpace F := ProperSpace.of_locallyCompactSpace F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : IsTopologicalAddGroup (Space G) := IsModuleTopology.isTopologicalAddGroup F _
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  obtain ⟨_, _, _⟩ := CartanExponentialProof.lie_top (G := G)
  obtain ⟨R, hR, hcov⟩ := compact_cover hG i hi ν hν
  obtain ⟨d, w, e, he⟩ := adjoint_coordinates i hi
  let π : F := SplitTorusValuation.uniformizerUnit F
  have hp : 0 < ‖π‖ := norm_pos_iff.mpr (Units.ne_zero _)
  have hp' : ‖π‖ < 1 := tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    (SplitTorusValuation.tendsto_uniformizerUnit_pow_zero F)
  let A := fun y : cocharacterLattice S => uniformizerPowers i (.ofAdd y)
  let : DistribMulAction (rationalPoints G) (Space G) :=
    { (inferInstance : MulAction (rationalPoints G) (Space G)) with
      smul_zero := fun g => (RationalLie.conjugation G g).map_zero
      smul_add := fun g => (RationalLie.conjugation G g).map_add }
  have hc : ∀ (g : rationalPoints G) (c : F) (v : Space G), g • (c • v) = c • (g • v) :=
    fun g => (RationalLie.conjugation G g).map_smul
  have hrep := replacement (torus G x) A w π hp hp' e.toContinuousLinearEquiv
    he hc R hR hcov U V hU hUV hV hprop a ha B hB
  obtain ⟨b, W, hW, hX⟩ := hrep
  exact ⟨d, w, b, R, W, hR, hW, hX⟩

end CartanTruncation

open CartanTruncation in
/-- Normalized group truncations with polynomially many contributing cells. -/
theorem cartanTruncation : CartanTruncationStatement.{u} := by
  intro F _ _ _ _ _ G _ _ hG x hx dt hdt
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  obtain ⟨_, _, _⟩ := CartanExponentialProof.lie_top (G := G)
  obtain ⟨V, hxV, hV, hprop⟩ := compactness_near hG hx
  obtain ⟨U, hu, hUV, hU⟩ := local_compact_nhds (hV.mem_nhds hxV)
  refine ⟨U, hu, fun a ha _ B hB => ?_⟩
  obtain ⟨N, ρ, hρ⟩ := Plancherel.exists_isClosedSubgroup_fin_succ G
  obtain ⟨S, i, ν, hi, hν⟩ := exists_maximalSplitTorus_genericCocharacter hG
  obtain ⟨K, hK, hKo, hsep⟩ := separated_parameters i hi ρ hρ
  let A := fun y : cocharacterLattice S => uniformizerPowers i (.ofAdd y)
  obtain ⟨d, w, b, R, W, hR, hW, hX⟩ := parameters hG i hi ν hν x U V hU hUV hV hprop a ha B hB
  have : ContinuousSMul (rationalPoints G) (Space G) := RationalLie.adjoint_continuous G
  have hT : IsClosed (torus G x : Set (rationalPoints G)) :=
    isClosed_eq (f := fun g : rationalPoints G => g • x) (g := fun _ => x)
      (continuous_id.smul continuous_const) continuous_const
  have hvol := torusHeightBallVolume hx dt ρ hρ
  have hcount1 := counting.{u,u,0} (Γ := rationalPoints G) (torus G x) hT dt hdt
  have hcount2 := hcount1 (rationalHeight (F := F) ρ)
    (rationalHeight_one ρ) (rationalHeight_inv ρ) (rationalHeight_mul_le ρ)
    (continuous_rationalHeight ρ) (isCompact_rationalHeight_le ρ hρ) (height_open ρ)
    hvol K hK hKo (L := cocharacterLattice S)
  have hA : ∀ y z : cocharacterLattice S, A (y + z) = A y * A z := by
    intro y z
    unfold A
    rw [ofAdd_add, map_mul]
  have hcount3 := hcount2 A hA hsep («ι» := Fin d)
  have hcount := hcount3 w b R W hR hW (fun n : ℕ => {g : rationalPoints G | ∃ y ∈ U, a ^ n • (g⁻¹ • y) ∈ B}) hX
  obtain ⟨C, s, hC, h⟩ := hcount
  exact ⟨K, C, s, hK, hKo, hC, h⟩

end Langlands.Endoscopy.LieKernel
