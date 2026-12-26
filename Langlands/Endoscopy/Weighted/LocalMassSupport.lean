import Langlands.Endoscopy.Weighted.BottomMass
import Langlands.Endoscopy.Weighted.DecomposedCharacter
import Langlands.Endoscopy.Weighted.ChartDiscriminant
import Langlands.Endoscopy.Weighted.WeightedCount
import Langlands.Analysis.Local.QuotientMass

/-! # Integral representatives and support of the unweighted class sum -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open MeasureTheory QuotientIntegration ActionOrbital MulAction TopologicalSpace
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard GeometricLie
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000

variable {F : Type u} [Field F]

namespace LieSumData
variable (D : LieSumData F)

/-- Some rational class meets the unit lattice under the group action. -/
def HasIntegralCoset : Prop := ∃ (c : D.C) (g : D.G), g⁻¹ • D.point c ∈ D.U

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a : Submodule ℝ E}
    (m : D.Measures) (H : ∀ c, LeftQuotient (stabilizer D.G (D.point c)) → Finset E → a)

theorem mass_eq_zero_of_no_integralCoset (χ : D.C → ℂ) (hn : ¬D.HasIntegralCoset) :
    (HeightBlock.ofLie D m χ H).mass = 0 := by
  apply Finset.sum_eq_zero
  intro c _
  have hf : (HeightBlock.ofLie D m χ H).f c = 0 := by
    funext t
    induction t using Quotient.inductionOn with
    | _ g =>
      change χ c * ((lieDiscriminantFactor F (D.point c) : ℂ) * unitTest D.U (g⁻¹ • D.point c)) = 0
      rw [unitTest, Set.indicator_of_notMem (fun h => hn ⟨c, g, h⟩), mul_zero, mul_zero]
  rw [hf]
  exact integral_zero _ _

/-- Right multiplication by an open subgroup preserving the lattice gives
an open set of positive density in the centralizer quotient. -/
theorem positiveMassSupport_of_mem [SecondCountableTopology D.G] (K : OpenSubgroup D.G)
    (hk : ∀ k ∈ K, ∀ x ∈ D.U, k⁻¹ • x ∈ D.U)
    (hd : ∀ c, 0 < lieDiscriminantFactor F (D.point c)) (hg : D.HasIntegralCoset) :
    (HeightBlock.ofLie D m (fun _ => 1) H).PositiveMassSupport := by
  constructor
  · intro c
    apply Filter.Eventually.of_forall
    intro t
    induction t using Quotient.inductionOn with
    | _ g =>
      change 0 ≤ (1 * ((lieDiscriminantFactor F (D.point c) : ℂ) * unitTest D.U (g⁻¹ • D.point c))).re
      by_cases h : g⁻¹ • D.point c ∈ D.U
      · simpa [unitTest, h] using (hd c).le
      · simp [unitTest, h]
  · obtain ⟨c, g, hg⟩ := hg
    refine ⟨c, ?_⟩
    let T := stabilizer D.G (D.point c)
    have ho := isOpen_compactOpenDoubleCoset T K (DoubleCoset.mk T K.toSubgroup g)
    rw [compactOpenDoubleCoset_mk] at ho
    have := (m.compatible c).isOpenPosMeasure
    refine lt_of_lt_of_le (ho.measure_pos (m.ν c) ⟨_, 1, K.one_mem, rfl⟩) (measure_mono ?_)
    rintro _ ⟨k, hk', rfl⟩
    have h : (g * k)⁻¹ • D.point c ∈ D.U := by
      rw [mul_inv_rev, mul_smul]
      exact hk k hk' _ hg
    change (1 * ((lieDiscriminantFactor F (D.point c) : ℂ) * unitTest D.U ((g * k)⁻¹ • D.point c))).re ≠ 0
    rw [unitTest, Set.indicator_of_mem h, mul_one, one_mul, Complex.ofReal_re]
    exact (hd c).ne'

end LieSumData

namespace LocalLieFamily
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
  (U : LocalLieFamily C e) (b : RegularParameter π ρ S)

theorem discriminantFactor_pos (c : (U.family.data b).C) :
    0 < lieDiscriminantFactor F ((U.family.data b).point c) := by
  obtain ⟨Z, hz, hr⟩ := b.property.1
  obtain ⟨A⟩ := OrdinaryChart.nonempty U (weylUnitCentralizer _ C.P.toSplitPinning) b Z hz
  have hd := (map_ne_zero (algebraMap F (SeparableClosure F))).mp
    ((A.discriminant hr c).trans_ne hr.rootProduct_ne_zero)
  exact Real.sqrt_pos.2 ((LocalField.residueNormalizedAbsoluteValue F).pos hd)

theorem mass_pos_of_mem (hc : C.Integral) (he : InvariantFrame ρ e)
    (hg : (U.family.data b).HasIntegralCoset) :
    0 < (U.localBlock b (fun _ => 1)).mass.re := by
  have : SecondCountableTopology (U.family.data b).G := rationalPoint_secondCountableTopology F C.G
  apply HeightBlock.mass_re_pos _ (U.leviBlock hc C.leviDirections he b (fun _ => 1)).integrable_density
  exact (U.family.data b).positiveMassSupport_of_mem (U.measures b)
    (fun _ t => U.chamberHeight (C.chamberEquiv e) t.out)
    ⟨C.B.integralPoints, C.B.isOpen_integralPoints_localField⟩
    (fun _ hk x hx => (RationalLie.smul_mem_lattice C.B (C.B.integralPoints.inv_mem hk) x).mpr hx)
    (U.discriminantFactor_pos b) hg

theorem mass_ne_zero_iff (hc : C.Integral) (he : InvariantFrame ρ e) :
    (U.localBlock b (fun _ => 1)).mass ≠ 0 ↔ (U.family.data b).HasIntegralCoset := by
  constructor
  · intro hn
    by_contra hg
    exact hn ((U.family.data b).mass_eq_zero_of_no_integralCoset (U.measures b)
      (fun _ t => U.chamberHeight (C.chamberEquiv e) t.out) (fun _ => 1) hg)
  · intro hg h
    have hp := U.mass_pos_of_mem b hc he hg
    rw [h, Complex.zero_re] at hp
    exact (lt_irrefl _ hp)

end LocalLieFamily
end Langlands.Endoscopy.Weighted
