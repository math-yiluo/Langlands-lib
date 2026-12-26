import Langlands.Endoscopy.Weighted.RootFaceShell

/-! # The normalized transverse moment by integration in the ambient group -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme MeasureTheory MulAction
open Langlands.AlgebraicGeometry.PointTopology Plancherel QuotientIntegration
open Nonstandard SimultaneousTransfer RationalLie ActionOrbital GMFamily InvariantCut Classical
open scoped ValuativeRel CategoryTheory.MonObj GroupScheme.Lie.FieldLie RationalLie

universe u v a b c w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option maxRecDepth 14000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel actualDescentLieTop descentPointGroup affine_cell affine_cell_source finiteType_cell
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type v} [Group Γ] [Finite Γ]

namespace LocalLieFamily
variable {D : BasedDatum} {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
    {V : Type w} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D} (U : LocalLieFamily C e)
    {i : D.I} (P : C.RootFace i) (h : C.Integral) (b : RegularParameter π ρ S)

local notation "q₀" => LocalField.residueCardinality F
local notation "X" => U.family.data b
local notation "d₀" => ‖InvariantCut.corootPoint (LocalLevi.invariantCut C) e i‖
local notation "a₀" => Subtype.val (LocalLevi.RootFace.pos P)
local notation "λ₀" => C.modelVector h (C.chartVector a₀)
local notation "x" c:arg => U.facePoint h (C.chartVector a₀) (Eq.ge (C.chart_zeros a₀)) b c

theorem shellWeight_of_rootFace (he : InvariantFrame ρ e) (hi : i ∉ S)
    (hu : U.HasRadicalRepresentatives b P.pos.val P.neg.val i) (c : LeviClasses (U.y b))
    (hr : lieDiscriminantFactor F (x c) / lieDiscriminantFactor F ((X).point c) = q₀) :
    ToralCell.ShellWeight C.B (λ₀) (x c) (U.faceWeight P.ν) d₀ := by
  intro l t k g hg
  have hm : rationalPoints.map (C.B.cellLeviHom (λ₀)) l ∈ (rationalPoints.map C.i).range := by
    change _ ∈ (SubgroupFunctor.range C.i).rationalPoints
    rw [((C.centralizer_iff _).mpr (C.chart_zeros a₀)).2]
    change _ ∈ C.faceGroup (C.chartVector a₀)
    rw [← C.faceGroup_range _ h]
    exact ⟨l, rfl⟩
  obtain ⟨m, hm⟩ := hm
  dsimp only [g] at hg ⊢
  rw [← hm, U.faceWeight_levi_mul, U.faceWeight_mul_integral _ _ _ k.property]
  split_ifs with ht
  · exact U.rootFaceWeight_integral P he hi ht
  have hn : (t : rationalPoints C.G) ∈ C.radical (C.chartVector a₀) := by
    unfold LocalLevi.radical
    rw [← C.generic_modelVector h]
    exact t.property
  apply U.faceWeight_of_oppositePole P he hi hn
  apply LocalLevi.oppositePole_of_representatives h
    (U.facePoint_cell h (C.chartVector a₀) (C.chart_zeros a₀).ge b c)
    (U.facePoint_image h (C.chartVector a₀) (C.chart_zeros a₀).ge b c) hr m (hu c m) _ hn ht
  rw [← hm, ← mul_assoc, mul_inv_rev, mul_smul,
    smul_mem_lattice C.B (C.B.integralPoints.inv_mem k.property), U.facePoint_image] at hg
  exact hg

theorem rootFaceIntegral (he : InvariantFrame ρ e) (hi : i ∉ S)
    (hu : U.HasRadicalRepresentatives b P.pos.val P.neg.val i)
    (hr : ∀ c : LeviClasses (U.y b),
      lieDiscriminantFactor F (x c) / lieDiscriminantFactor F ((X).point c) = q₀)
    (χ : LeviClasses (U.y b) → ℂ) :
    U.faceIntegral P.ν b χ = ((d₀ * (1 - (q₀ : ℝ)⁻¹) : ℝ) : ℂ) * (U.localBlock b χ).mass := by
  have hq : 1 ≤ (q₀ : ℝ) := by exact_mod_cast (LocalField.residueCardinality_gt_one F).le
  rw [faceIntegral, HeightBlock.mass, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  obtain ⟨A⟩ := (U.exists_faceMeasures h (C.chartVector a₀) (C.chart_zeros a₀).ge b).choose_spec c
  have hn : ∀ t, 0 ≤ U.orbitFaceWeight P.ν b c t := by
    intro t
    rw [← Quotient.out_eq t, U.orbitFaceWeight_mk]
    exact measureReal_nonneg
  exact RationalLie.CellRow.Comparison.shell_measureAt
    (B := U.faceRow h (C.chartVector a₀) (C.chart_zeros a₀).ge b) (c := c)
    (m := U.faceMeasures h (C.chartVector a₀) (C.chart_zeros a₀).ge b) (z := (X).point c)
    (U.facePoint_image h (C.chartVector a₀) (C.chart_zeros a₀).ge b c)
    ((U.measures b).ν c) A (U.facePoint_cell h (C.chartVector a₀) (C.chart_zeros a₀).ge b c)
    (U.orbitFaceWeight P.ν b c) (U.locallyConstant_orbitFaceWeight P.ν b c).continuous.measurable
    hn (norm_nonneg _) hq (hr c) (U.shellWeight_of_rootFace P h b he hi hu c (hr c))
    (χ c) (lieDiscriminantFactor F ((X).point c) : ℂ)

theorem rootMoment_of_transverse (he : InvariantFrame ρ e) {Z : ToralPoint D (SeparableClosure F)}
    (hz : toralOrbit S Z = b.val) (ht : ToralPoint.Transverse F Z S i)
    (hs : ∀ j ∈ S, LocalField.algebraicExtensionAddValuation F (SeparableClosure F)
      (Z (D.datum.root j)) = 0) {d : F} (hd : algebraMap F (SeparableClosure F) d = Z (D.datum.root i))
    (χ : LeviClasses (U.y b) → ℂ) : U.rootMoment h b χ i =
      ((1 - (q₀ : ℝ)⁻¹ : ℝ) : ℂ) * (U.localBlock b χ).mass := by
  obtain ⟨P⟩ := C.exists_rootFace ht.outside
  have hsub := (C.invariantCut.rootLevi i).contains.trans P.zeros.ge
  have hn : (d₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (C.invariantCut.corootPoint_ne_zero he ht.outside))
  rw [rootMoment, rootLeviValue, ← U.faceLeviValue_eq_localLeviValue h P.ν hsub b χ _ P.zeros,
    ← U.faceIntegral_eq_faceLeviValue h P.ν hsub b χ,
    U.rootFaceIntegral P h b he ht.outside (U.rootFaceRepresentatives P he h hz ht hs hd)
      (U.chart_ratio_of_transverse h b hz ht P.pos.val) χ,
    Complex.ofReal_mul, div_eq_iff hn]
  ring

end LocalLieFamily

/-- The transverse moment is the unweighted mass times the proportion
of nonzero residue classes. -/
theorem transverseMoment (π : UnramifiedQuotient F Γ) (p : ℕ) [Fact p.Prime] [CharP F p] :
    TransverseMomentStatement.{u,v,a,b,c,w} π p := by
  intro D ρ S V _ _ _ e C U _ _ he h b Z hz _ hs i ht d hd _ χ
  exact U.rootMoment_of_transverse h.integral.pinning b he hz ht hs hd χ

end Langlands.Endoscopy.Weighted
