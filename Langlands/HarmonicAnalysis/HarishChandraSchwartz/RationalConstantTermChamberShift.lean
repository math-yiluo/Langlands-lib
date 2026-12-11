import Langlands.BruhatTits.Unipotent.CocharacterEscape
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalMinimalLeviHeight
import Langlands.Representation.Jacquet.StandardDynamicConstantTerm

/-! # Shifting minimal-Levi points into the constant-term threshold region -/

noncomputable section

set_option maxHeartbeats 1000000

universe u

open AlgebraicGeometry CategoryTheory Filter TensorProduct Topology
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {i : S.toGrp ⟶ G} {ν : cocharacterLattice S}

/-- The value of a cocharacter at a field unit, viewed in the actual minimal Levi. -/
def minimalLeviCocharacterPoint (ζ : cocharacterLattice S) (τ : Fˣ) :
    standardLeviPoints i ν ∅ :=
  Standard.leviPointsEquiv i ν ∅
    (rationalPoints.map (Standard.leviTorusHom i ν ∅)
      (CocharacterUniformizer.cocharacterPoints F S ζ τ))

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsAffineHom G.X.hom] in
private theorem rationalPoints_map_comp_apply {H₁ H₂ H₃ : GroupScheme (Spec (CommRingCat.of F))}
    (f : H₁ ⟶ H₂) (g : H₂ ⟶ H₃) (x : rationalPoints H₁) :
    rationalPoints.map (f ≫ g) x = rationalPoints.map g (rationalPoints.map f x) := by
  simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
@[simp] theorem coe_minimalLeviCocharacterPoint (ζ : cocharacterLattice S) (τ : Fˣ) :
    (minimalLeviCocharacterPoint (i := i) (ν := ν) ζ τ : rationalPoints G) =
      BruhatTits.DynamicUnipotentContainment.cocharPoint (CommGroupScheme.groupHom ζ ≫ i) τ := by
  rw [minimalLeviCocharacterPoint, Standard.leviPointsEquiv_val,
    ← rationalPoints_map_comp_apply, Standard.leviTorusHom_comp,
    BruhatTits.DynamicUnipotentContainment.cocharPoint_comp_eq_map_cocharacterPoints]

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν)

/-- The minimal-Levi height vector of a cocharacter value is its cocharacter times the
normalized additive order of the field unit. -/
theorem rationalMinimalH0_minimalLeviCocharacterPoint (ζ : cocharacterLattice S) (τ : Fˣ) :
    rationalMinimalH0 hG hi hν (minimalLeviCocharacterPoint ζ τ) =
      ((fieldOrderUnits F τ).toAdd : ℝ) ⊗ₜ[ℤ] ζ := by
  unfold rationalMinimalH0 minimalLeviCocharacterPoint
  rw [MulEquiv.symm_apply_apply]
  symm
  apply (BruhatTits.Cartan.eq_centralizerValuation_iff _ _ _ _).mpr
  intro χ
  rw [RealTorusSpace.eval_tmul, ← rationalCharacterValuation_characterRestrict,
    rationalCharacterValuation_apply]
  have hEval := CocharacterUniformizer.rationalCharacterEval_cocharacterPoints F S
    (BruhatTits.Cartan.characterRestriction (Standard.leviTorusHom i ν ∅) χ) ζ τ
  simp only [BruhatTits.Cartan.characterRestriction, AddMonoidHom.comp_apply,
    AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, AddEquiv.symm_apply_apply] at hEval
  rw [hEval, map_zpow, toAdd_zpow, smul_eq_mul, Int.cast_mul]
  simp only [BruhatTits.Cartan.characterRestriction, AddMonoidHom.comp_apply,
    AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  exact mul_comm _ _

private theorem rationalMinimalH0_pow (x : standardLeviPoints i ν ∅) (n : ℕ) :
    rationalMinimalH0 hG hi hν (x ^ n) = (n : ℝ) • rationalMinimalH0 hG hi hν x := by
  induction n with
  | zero => simp [rationalMinimalH0]
  | succ n ih =>
    rw [pow_succ, rationalMinimalH0_mul, ih, Nat.cast_succ, add_smul, one_smul]

variable [LocallyOfFiniteType G.X.hom]

/-- An offset at most linear in matrix height takes every Levi-dominant uniformizer point
into the full constant-term threshold region. All further positive powers of the same shift
preserve the threshold. -/
def RationalConstantTermChamberShiftStatement
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {S : CommGroupScheme (Spec (CommRingCat.of F))} {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {i : S.toGrp ⟶ G} {ν : cocharacterLattice S} (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) [LocallyOfFiniteType G.X.hom] : Prop :=
  ∀ {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N)), IsClosedSubgroup ρ →
  ∀ {J : Set (characterLattice S)} {ζ : cocharacterLattice S}, IsStandardCocharacter i ν J ζ →
  ∀ (τ : Fˣ), Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0) →
  ∀ t : ℝ, 0 ≤ t → ∃ C : ℝ, 0 < C ∧
  ∀ y : cocharacterLattice S, (∀ α ∈ J, 0 ≤ latticePairing S α y) →
    ∃ n : ℕ, (n : ℝ) ≤ C * (1 + rationalHeight (F := F) ρ
      (minimalLeviUniformizer (i := i) (ν := ν) y : rationalPoints G)) ∧
      ∀ k : ℕ, minimalLeviUniformizer (i := i) (ν := ν) y *
        minimalLeviCocharacterPoint ζ τ ^ (n + k) ∈ rationalConstantTermThresholdRegion hG hi hν J t

/-- Root pairings give a uniform choice of the linear bound on the shift. -/
theorem rationalConstantTermChamberShift : RationalConstantTermChamberShiftStatement hG hi hν := by
  classical
  intro N _ ρ hρ J ζ hζ τ hτ t ht
  let r := (fieldOrderUnits F τ).toAdd
  have hr : 0 < r := by
    have h := Jacquet.residueNormalizedAbsoluteValue_lt_one_of_tendsto_pow hτ
    rw [← fieldNormUnits_val F τ, fieldNormUnits_zpow] at h
    have hq : (1 : ℝ) < LocalField.residueCardinality F := by
      exact_mod_cast LocalField.residueCardinality_gt_one F
    have h' := (zpow_lt_one_iff_right₀ hq).mp h
    omega
  let B := (hi.isSplitSubtorus.1.finite_simpleRelativeRoots i ν).toFinset.filter (· ∉ J)
  choose C hC hbound using fun α : characterLattice S =>
    exists_abs_latticePairing_le i hi.isSplitSubtorus.2 ρ hρ α
  let w (α : characterLattice S) : ℝ := (r : ℝ) * (latticePairing S α ζ : ℝ)
  have hw (α : characterLattice S) (hα : α ∈ B) : 0 < w α := by
    have hm := Finset.mem_filter.mp hα
    exact mul_pos (by exact_mod_cast hr)
      (by exact_mod_cast hζ.2.2 α ((Set.Finite.mem_toFinset _).mp hm.1) hm.2)
  let D := ∑ α ∈ B, (t + C α) / w α
  have hD : 0 ≤ D := Finset.sum_nonneg fun α hα =>
    div_nonneg (add_nonneg ht (hC α).le) (hw α hα).le
  refine ⟨D + 1, by linarith, fun y hy => ?_⟩
  let x := minimalLeviUniformizer (i := i) (ν := ν) y
  let height := 1 + rationalHeight (F := F) ρ (x : rationalPoints G)
  have hh : 1 ≤ height := by
    dsimp only [height]
    linarith [rationalHeight_nonneg ρ (x : rationalPoints G)]
  let n := ⌈D * height⌉₊
  refine ⟨n, ?_, fun k => ?_⟩
  · have hceil : (n : ℝ) < D * height + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hD (zero_le_one.trans hh))
    linarith
  have hpair (α : characterLattice S) :
      RealTorusSpace.eval S α (rationalMinimalH0 hG hi hν
        (x * minimalLeviCocharacterPoint ζ τ ^ (n + k))) =
        (latticePairing S α y : ℝ) + ((n : ℝ) + k) * w α := by
    rw [rationalMinimalH0_mul, rationalMinimalH0_pow, map_add, map_smul,
      rationalMinimalH0_minimalLeviUniformizer, rationalMinimalH0_minimalLeviCocharacterPoint,
      RealTorusSpace.eval_tmul, RealTorusSpace.eval_tmul, one_mul, smul_eq_mul, Nat.cast_add]
  have hout (α : characterLattice S) (hα : α ∈ simpleRelativeRoots i ν \ J) :
      t ≤ RealTorusSpace.eval S α (rationalMinimalH0 hG hi hν
        (x * minimalLeviCocharacterPoint ζ τ ^ (n + k))) := by
    have hαB : α ∈ B :=
      Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hα.1, hα.2⟩
    have hsum : (t + C α) / w α ≤ D := Finset.single_le_sum
      (fun a ha => div_nonneg (add_nonneg ht (hC a).le) (hw a ha).le) hαB
    have hmul := (div_le_iff₀ (hw α hαB)).mp hsum
    have hn : D * height ≤ (n : ℝ) := Nat.le_ceil _
    have hshift : (t + C α) * height ≤ ((n : ℝ) + k) * w α := by
      calc
        _ ≤ (D * w α) * height := mul_le_mul_of_nonneg_right hmul (zero_le_one.trans hh)
        _ = (D * height) * w α := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) k])
          (hw α hαB).le
    have hβ : |(latticePairing S α y : ℝ)| ≤ C α * height := by
      simpa only [height, x, coe_minimalLeviUniformizer] using hbound α y
    rw [hpair]
    nlinarith only [neg_abs_le (latticePairing S α y : ℝ), hβ, hshift,
      mul_nonneg ht (sub_nonneg.mpr hh)]
  refine ⟨fun α hα => ?_, hout⟩
  by_cases hj : α ∈ J
  · have hz := hζ.2.1 α hj
    rw [hpair α, show w α = 0 by simp [w, hz], mul_zero, add_zero]
    exact_mod_cast hy α hj
  · exact ht.trans (hout α ⟨hα, hj⟩)

end Langlands.HarishChandraSchwartz
