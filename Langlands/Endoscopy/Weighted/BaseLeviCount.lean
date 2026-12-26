import Langlands.Endoscopy.Weighted.WeightedCount
import Langlands.Endoscopy.Weighted.LocalFaceStandard
import Langlands.Endoscopy.Weighted.LocalLeviBlock
import Langlands.Endoscopy.Weighted.BottomMass
import Langlands.Endoscopy.Weighted.DecomposedCharacter
import Langlands.Endoscopy.Weighted.TransverseDiscriminant

/-! # Counting integral cosets on the base Levi -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration TopologicalSpace
open Nonstandard SimultaneousTransfer RationalLie ActionOrbital GeometricLie
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie GeometricLie ENNReal

universe u v w i j k
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

variable {F : Type u} [Field F]

namespace LieSumData
variable (D : LieSumData F) (c : D.C) (K : OpenSubgroup D.G)

/-- Multiplicity count of the integral double cosets, with index taken
inside a specified compact subgroup of the centralizer. -/
def cosetCount (T : Subgroup (stabilizer D.G (D.point c))) : ℝ≥0∞ :=
  let H := stabilizer D.G (D.point c)
  ∑' d : DoubleCoset.Quotient (H : Set D.G) (K : Set D.G),
    D.U.indicator (fun _ => (1 : ℝ≥0∞)) (d.out⁻¹ • D.point c) *
      ((cosetStabilizer D.G H K.toSubgroup d.out).relIndex T : ℝ≥0∞)

variable (hw : ∀ g, arthurWeight D.μ (D.Y c (Quotient.mk _ g)) = 1)

include hw in
theorem weightedUnit_eq_indicator (g : D.G) :
    D.weightedUnit c (Quotient.mk _ g) = D.U.indicator (fun _ => (1 : ℝ)) (g⁻¹ • D.point c) := by
  unfold weightedUnit
  rw [hw, one_mul]
  rfl

include hw in
theorem weightedCount_eq_cosetCount (T : Subgroup (stabilizer D.G (D.point c))) :
    D.weightedCount c K T = D.cosetCount c K T := by
  unfold weightedCount cosetCount
  refine tsum_congr fun d => congrArg (· * _) ?_
  change ENNReal.ofReal (D.weightedUnit c (Quotient.mk _ d.out)) = _
  rw [D.weightedUnit_eq_indicator c hw]
  by_cases h : d.out⁻¹ • D.point c ∈ D.U
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem h, ENNReal.ofReal_one]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h, ENNReal.ofReal_zero]

end LieSumData

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

namespace RationalLie.CellRow
variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] {M : IntegralModel ↥𝒪[F] F G}
    {ξ : (Gm (Spec (CommRingCat.of ↥𝒪[F]))).toGrp ⟶ M.group}
    (B : CellRow.{u,i,j,k} M ξ)

local notation "L₀" => M.cellLevi ξ
local notation "j₀" => M.cellLeviHom ξ
local notation "K₀" => CentralizerArrangement.unitOn M (j₀) (M.cellLeviHom_closed ξ)

/-- The unweighted count on a cell Levi, with the ambient units pulled back. -/
def cosetCount {m : B.row.Measures} (hs : m.Standard) (c : B.C) : ℝ≥0∞ :=
  B.row.cosetCount c ⟨(K₀).K, (K₀).isOpen⟩ (hs c).choose

theorem unitTerm_of_weight_one {m : B.row.Measures} (hs : m.Standard) (c : B.C)
    (hw : ∀ g, arthurWeight B.dv (B.Y c (Quotient.mk _ g)) = 1) :
    B.row.unitTerm m c = (lieDiscriminantFactor F (B.point c) : ℂ) *
      ((B.cosetCount hs c).toReal : ℂ) := by
  have : T2Space B.row.G := rationalPoint_t2Space F (L₀)
  have : SecondCountableTopology B.row.G := rationalPoint_secondCountableTopology F (L₀)
  obtain ⟨ht, hmax, htm⟩ := (hs c).choose_spec
  let K : OpenSubgroup B.row.G := ⟨(K₀).K, (K₀).isOpen⟩
  have hk : ∀ g k : rationalPoints (L₀), k ∈ K → B.row.weightedUnit c (Quotient.mk _ (g * k)) =
      B.row.weightedUnit c (Quotient.mk _ g) := by
    intro g k h
    rw [B.row.weightedUnit_eq_indicator c hw, B.row.weightedUnit_eq_indicator c hw]
    have hm : rationalPoints.map (j₀) k ∈ M.integralPoints := h
    change (Lie.targetMapLieHom (j₀) F ⁻¹' lattice M).indicator (fun _ => (1 : ℝ))
      ((g * k)⁻¹ • B.point c) = (Lie.targetMapLieHom (j₀) F ⁻¹' lattice M).indicator
        (fun _ => (1 : ℝ)) (g⁻¹ • B.point c)
    classical
    rw [mul_inv_rev, mul_smul, Set.indicator_apply, Set.indicator_apply,
      Set.mem_preimage, Set.mem_preimage, ← LeviDescentActual.smul_targetMapLieHom, map_inv,
      smul_mem_lattice M (M.integralPoints.inv_mem hm)]
  rw [B.row.unitTerm_eq_count c m K (K₀).isCompact B.mass (hs c).choose ht hmax htm hk,
    B.row.weightedCount_eq_cosetCount c K hw]
  rfl

end RationalLie.CellRow

namespace LocalLieFamily
variable {Γ : Type v} [Group Γ] [Finite Γ] {D : BasedDatum}
    {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
    (U : LocalLieFamily C e) (h : C.Integral) (hs : U.Standard)
    (b : RegularParameter π ρ S) (χ : LeviClasses (U.y b) → ℂ)

local notation "τ" => C.chartVector 0
local notation "R₀" => U.faceRow h (τ) (Eq.ge (C.chart_zeros 0)) b

theorem chartWeight_one (a : Fin (C.parabolics.n + 1)) (g : rationalPoints C.G) :
    U.faceWeight (C.chartVector a) g = 1 := by
  have : Nonempty (C.refinements (C.chartVector a)) := ⟨⟨a, (C.chart_range a).le⟩⟩
  rw [faceWeight, C.chart_zeros, relativeFlat, Submodule.inf_orthogonal_eq_bot,
    ← projectedWeight_eq_paired, projectedWeight_bot]

/-- The class sum of integral coset counts on the base Levi. -/
def baseCount : ℂ :=
  letI := (U.orbit b).finite
  letI := Fintype.ofFinite (LeviClasses (U.y b))
  ∑ c : LeviClasses (U.y b), χ c *
    (((R₀).cosetCount (U.faceMeasures_standard h (τ) (Eq.ge (C.chart_zeros 0)) b hs) c).toReal : ℂ)

include hs in
theorem mass_eq_baseCount (he : InvariantFrame ρ e) (d : ℝ)
    (hd : ∀ c, lieDiscriminantFactor F (U.facePoint h (τ) (Eq.ge (C.chart_zeros 0)) b c) = d) :
    (U.localBlock b χ).mass = (d : ℂ) * U.baseCount h hs b χ := by
  have hm := (U.leviBlock h C.leviDirections he b χ).value_bot
  change U.localLeviValue h b χ ⊥ = (U.localBlock b χ).mass at hm
  rw [← hm, ← U.faceLeviValue_eq_localLeviValue h (τ) (Eq.ge (C.chart_zeros 0)) b χ ⊥ (C.chart_zeros 0)]
  unfold faceLeviValue LieSumData.value lieClassSum baseCount
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have ht := (R₀).unitTerm_of_weight_one (U.faceMeasures_standard h (τ) (Eq.ge (C.chart_zeros 0)) b hs)
    c (fun g => (U.faceRow_weight h (τ) (Eq.ge (C.chart_zeros 0)) b c g).trans (U.chartWeight_one 0 _))
  exact (congrArg (χ c * ·) ht).trans (by rw [← hd c, mul_left_comm]; rfl)

include hs in
/-- A base root product of order `n` contributes the scalar `√(q⁻ⁿ)`. -/
theorem mass_eq_baseCount_of_order (he : InvariantFrame ρ e)
    {Z : ToralPoint D (SeparableClosure F)} (hz : toralOrbit S Z = b.val) {n : ℕ}
    (ho : LocalField.algebraicExtensionAddValuation F (SeparableClosure F) (Z.productOn S) =
      ((n : ℝ) : WithTop ℝ)) :
    (U.localBlock b χ).mass =
      (Real.sqrt ((LocalField.residueCardinality F : ℝ) ^ (-(n : ℤ))) : ℂ) *
        U.baseCount h hs b χ := by
  apply U.mass_eq_baseCount h hs b χ he
  intro c
  obtain ⟨A⟩ := OrdinaryChart.nonempty U (weylUnitCentralizer _ _) b Z hz
  have hx := A.face_discriminant h (τ) (Eq.ge (C.chart_zeros 0)) c
  have hx := hx.trans (congrArg Z.productOn (C.chart_zeros 0))
  have hn := (toralRegular_of_toralOrbit b hz).rootProduct_ne_zero
  rw [← Z.productOn_mul_compl S] at hn
  have hne := (map_ne_zero (algebraMap F (SeparableClosure F))).mp
    (hx.trans_ne (left_ne_zero_of_mul hn))
  obtain ⟨a, ha⟩ : ∃ a : ℤ, FML.ord F (lieDiscriminant F
      (U.facePoint h (τ) (Eq.ge (C.chart_zeros 0)) b c)) = (a : WithTop ℤ) :=
    ⟨_, FML.ord_of_ne_zero F hne⟩
  rw [← hx, LocalField.algebraicExtensionAddValuation_base_of_ord_eq F _ ha,
    WithTop.coe_inj] at ho
  have heq : a = (n : ℤ) := by exact_mod_cast ho
  rw [lieDiscriminantFactor, LocalField.residueNormalizedAbsoluteValue_of_ord_eq F ha, heq]

end LocalLieFamily
end Langlands.Endoscopy.Weighted
