import Langlands.BaseChange.CyclicIwahoriSimpleCosets
import Langlands.BaseChange.CyclicPrincipalSeriesIwahoriCoordinates
import Langlands.Group.GL.ComplexSphericalPrincipalSeries

/-!
# A simple principal-series intertwining integral

At a Weyl representative, the rank-one intertwining integrand agrees with
the identity-coordinate spherical integrand times one Weyl coordinate, with
a correction on one integral ball given by the reflected Weyl coordinate.
Integrating yields a two-coordinate formula in the chamber of convergence.
-/

noncomputable section

open ValuativeRel MeasureTheory Langlands.GeneralLinear Langlands.Induction
open Langlands.BushnellKutzko.SplitTypeJacquet Langlands.Conductor.UnramifiedPrincipalSeries
open scoped Classical NNReal ENNReal

namespace Langlands.BaseChange.CyclicPrincipalSeriesSimpleIntertwining

open CyclicIwahoriSimpleCosets CyclicPrincipalSeriesIwahoriCoordinates

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)

local notation "G" => GeneralLinear (m + 1) F
local notation "B₀" => upperTriangularSubgroup (m + 1) F
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "P" => GeneralLinear.permutation (m + 1) F
local notation "ιShape" => BlockShape.singletons (m + 1)
local notation "I" => rotationParahoric hπ ιShape

private theorem transvection_mem_iwahori {i j : Fin (m + 1)} (hij : i ≠ j) {c : F}
    (hc : valuation F c ≤ 1) (h : i < j ∨ valuation F c < 1) :
    transvectionUnit i j hij c ∈ I := by
  let c₀ : 𝒪[F] := ⟨c, (Valuation.mem_integer_iff _ _).mpr hc⟩
  let t := integralTransvection hij c₀
  apply (red_mem_parabolic_iff (B := ιShape) t).mp
  apply (BlockShape.singletons_mem_parabolic_iff _ _).mpr
  rw [red_integralTransvection]
  obtain hij' | hsmall := h
  · exact UpperTriangularMaximalSolvable.transvection_mem_upper hij' _
  · have hres : IsLocalRing.residue _ c₀ = 0 := (residue_eq_zero_iff_val c₀.property).mpr hsmall
    rw [hres, show transvectionUnit i j hij (0 : 𝓀[F]) = 1 from
      Units.ext (Matrix.transvection_zero i j)]
    exact (upperTriangularSubgroup (m + 1) 𝓀[F]).one_mem

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem transvection_mul_permutation_inv (w : W) {i j : Fin (m + 1)} (hij : i ≠ j)
    (c : F) :
    transvectionUnit i j hij c * P w⁻¹ =
      P w⁻¹ * transvectionUnit (w i) (w j) (w.injective.ne hij) c := by
  rw [← UpperTriangularMaximalSolvable.permutation_conjugate_transvection w i j hij c]
  simp only [← permutation_inv]
  group

variable {ϖ : Fˣ} (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ)
  {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ)

/-- In the coordinate at `w⁻¹`, the simple intertwining integrand differs from a
multiple of its spherical integrand on the integers in ascent, or on the maximal
ideal in descent. Here the order condition uses `w i` and `w j`, since the root
subgroup acts to the left of the inverse permutation matrix. -/
theorem simpleIntegrand {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (f : fixedVectors (principalSeries hϖ m hq z) (I).toSubgroup) (w : W) (c : F) :
    let s := Equiv.swap i j
    let g := (P s)⁻¹ * transvectionUnit i j (by omega : i ≠ j) c
    let x := evaluate hπ (normalizedCharacter hϖ m hq z) f
    value hϖ m f.val (g * P w⁻¹) =
      x w * value hϖ m (sphericalSection hϖ m hq z) g +
        if valuation F c < 1 ∨ (w i < w j ∧ valuation F c ≤ 1) then x (w * s) - x w else 0 := by
  have hlt : i < j := by omega
  let s := Equiv.swap i j
  let u := transvectionUnit i j hlt.ne c
  let g := (P s)⁻¹ * u
  let χ := normalizedCharacter hϖ m hq z
  let σ := characterRepresentation χ
  let x := evaluate hπ χ f
  change eval B₀ σ f.val (g * P w⁻¹) =
    x w * value hϖ m (sphericalSection hϖ m hq z) g +
      if valuation F c < 1 ∨ (w i < w j ∧ valuation F c ≤ 1) then x (w * s) - x w else 0
  by_cases hc : valuation F c < 1 ∨ (w i < w j ∧ valuation F c ≤ 1)
  · have hc₁ : valuation F c ≤ 1 := hc.elim le_of_lt And.right
    have hwu : w i < w j ∨ valuation F c < 1 := hc.elim Or.inr (fun h => Or.inl h.1)
    let k := transvectionUnit (w i) (w j) (w.injective.ne hlt.ne) c
    have hk : k ∈ I := transvection_mem_iwahori hπ _ hc₁ hwu
    have he : g * P w⁻¹ = P (w * s)⁻¹ * k := by
      have hp : (P s)⁻¹ * P w⁻¹ = P (w * s)⁻¹ := by
        simp only [mul_inv_rev, map_mul, permutation_inv]
      dsimp only [g, u, k]
      rw [mul_assoc, transvection_mul_permutation_inv, ← mul_assoc, hp]
    have hg : g ∈ Kint F m := by
      have hu : u ∈ Kint F m :=
        (integralTransvection hlt.ne ⟨c, (Valuation.mem_integer_iff _ _).mpr hc₁⟩).property
      exact mul_mem (inv_mem (AffineGeneric.permutation_mem_integralSubgroup s)) hu
    rw [he, eval_mul_of_mem_fixedVectors B₀ σ (I).toSubgroup f.property ⟨k, hk⟩,
      sphericalSection_integral hϖ m hq z hg, ite_eq_left hc]
    change x (w * s) = x w * 1 + (x (w * s) - x w)
    ring
  have hc₁ : 1 ≤ valuation F c := le_of_not_gt (fun h => hc (Or.inl h))
  have hc₀ : c ≠ 0 := fun h => by simp [h] at hc₁
  have hpos : 0 < valuation F c := zero_lt_one.trans_le hc₁
  have hinv : valuation F c⁻¹ ≤ 1 := by rw [map_inv₀, inv_le_one₀ hpos]; exact hc₁
  have hwu : w j < w i ∨ valuation F c⁻¹ < 1 := by
    by_cases hw : w i < w j
    · right
      rw [map_inv₀, inv_lt_one₀ hpos]
      exact lt_of_not_ge (fun h => hc (Or.inr ⟨hw, h⟩))
    · left
      exact lt_of_le_of_ne (le_of_not_gt hw) (w.injective.ne hlt.ne.symm)
  let l := transvectionUnit j i hlt.ne.symm c⁻¹
  let d : Fin (m + 1) → Fˣ :=
    fun r => if r = i then -(Units.mk0 c hc₀)⁻¹ else if r = j then Units.mk0 c hc₀ else 1
  let b : B₀ := ⟨transvectionUnit i j hlt.ne c⁻¹ * Iwasawa.diagonalUnits d,
    mul_mem (UpperTriangularMaximalSolvable.transvection_mem_upper hlt _)
      (diagonalUnits_mem_upperTriangular _ _)⟩
  let k := transvectionUnit (w j) (w i) (w.injective.ne hlt.ne.symm) c⁻¹
  have hk : k ∈ I := transvection_mem_iwahori hπ _ hinv hwu
  have hfct : g = b.val * l :=
    PositiveSpherical.permutation_inv_mul_transvectionUnit hij.symm hc₀
  have he : g * P w⁻¹ = b.val * P w⁻¹ * k := by
    rw [hfct, mul_assoc, show l * P w⁻¹ = P w⁻¹ * k from
      transvection_mul_permutation_inv w hlt.ne.symm c⁻¹, ← mul_assoc]
  have hl : l ∈ Kint F m :=
    (integralTransvection hlt.ne.symm ⟨c⁻¹, (Valuation.mem_integer_iff _ _).mpr hinv⟩).property
  have hsph : value hϖ m (sphericalSection hϖ m hq z) g = (χ b : ℂ) := by
    rw [hfct]
    exact sphericalSection_borel_mul_integral hϖ m hq z b hl
  rw [he, eval_mul_of_mem_fixedVectors B₀ σ (I).toSubgroup f.property ⟨k, hk⟩,
    eval_covariant B₀ σ f.val b, hsph, ite_eq_right hc, add_zero]
  change (χ b : ℂ) * x w = x w * (χ b : ℂ)
  exact mul_comm _ _

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
include hϖ in
private theorem smallBall_eq_preimage_integer :
    {c : F | valuation F c < 1} =
      (fun c : F => (ϖ : F)⁻¹ * c) ⁻¹' ((valuation F).integer : Set F) := by
  ext c
  change valuation F c < 1 ↔ valuation F ((ϖ : F)⁻¹ * c) ≤ 1
  by_cases hc : c = 0
  · simp [hc]
  obtain ⟨e, he⟩ := hϖ.2 c hc
  have hv := Iwasawa.valuation_pos (valuation F) ϖ
  rw [map_mul, map_inv₀, he,
    ← zpow_neg_one (valuation F (ϖ : F)), ← zpow_add₀ hv.ne',
    zpow_lt_one_iff_right_of_lt_one₀ hv hϖ.1,
    zpow_le_one_iff_right_of_lt_one₀ hv hϖ.1]
  omega

variable [MeasurableSpace F] [BorelSpace F]

include hϖ hq in
private theorem measureReal_smallBall (hord : FML.ord F (ϖ : F) = 1)
    (μ : Measure F) [μ.IsAddHaarMeasure] :
    μ.real {c : F | valuation F c < 1} = (q : ℝ)⁻¹ * μ.real ((valuation F).integer : Set F) := by
  have ho : MeasurableSet ((valuation F).integer : Set F) :=
    (Valuation.isOpen_integer (v := valuation F)).measurableSet
  have hscale : (BaseChange.residueAbsoluteNNReal F (ϖ : F)⁻¹)⁻¹ = (q : ℝ≥0)⁻¹ := by
    have hqNat : q = LocalField.residueCardinality F := hq
    have hbase : (PositiveSpherical.residueUnit F : ℝ≥0) = (q : ℝ≥0) := by
      rw [PositiveSpherical.residueUnit_val, ← hqNat]
    have h := PositiveSpherical.residueAbsoluteNNReal_zpow_inv hord (-1)
    simpa only [zpow_neg_one, Units.val_inv_eq_inv_val, hbase] using h
  have hm : Measurable (fun c : F => (ϖ : F)⁻¹ * c) :=
    (continuous_const.mul continuous_id).measurable
  rw [smallBall_eq_preimage_integer hϖ, measureReal_def, ← Measure.map_apply hm ho,
    BaseChange.map_mul_residueAbsolute F μ _ (inv_ne_zero ϖ.ne_zero),
    Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, hscale, NNReal.coe_inv, NNReal.coe_natCast]
  rfl

/-- In the chamber `‖z i / z j‖ < 1`, the actual simple intertwining integral
has a two-coordinate formula in the inverse Weyl evaluation model. -/
theorem simpleIntertwining {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (hord : FML.ord F (ϖ : F) = 1) (μ : Measure F) [μ.IsAddHaarMeasure]
    (hz : ‖((z i / z j : ℂˣ) : ℂ)‖ < 1)
    (f : fixedVectors (principalSeries hϖ m hq z) (I).toSubgroup) (w : W) :
    let s := Equiv.swap i j
    let a : ℂ := (z i / z j : ℂˣ)
    let x := evaluate hπ (normalizedCharacter hϖ m hq z) f
    ComplexSpherical.intertwining μ s (value hϖ m f.val) (P w⁻¹) =
      (μ.real ((valuation F).integer : Set F) : ℂ) *
        (((1 - (q : ℂ)⁻¹ * a) / (1 - a)) * x w +
          (if w i < w j then 1 else (q : ℂ)⁻¹) * (x (w * s) - x w)) := by
  have hlt : i < j := by omega
  let s := simpleReflection i j
  let a : ℂ := (z i / z j : ℂˣ)
  let g (c : F) := (P s)⁻¹ * transvectionUnit i j hlt.ne c
  let x := evaluate hπ (normalizedCharacter hϖ m hq z) f
  let O : Set F := (valuation F).integer
  let H : Set F := if w i < w j then O else {c : F | valuation F c < 1}
  let φ := value hϖ m (sphericalSection hϖ m hq z)
  let ψ (c : F) := φ (g c)
  have htrans (c : F) :
      PositiveSpherical.transvectionUnit i j (PositiveSpherical.ne_of_succ hij.symm) c =
        transvectionUnit i j hlt.ne c := Units.ext rfl
  have hball (c : F) :
      c ∈ H ↔ valuation F c < 1 ∨ (w i < w j ∧ valuation F c ≤ 1) := by
    by_cases hw : w i < w j
    · change c ∈ (if w i < w j then O else _) ↔ _
      rw [ite_eq_left hw]
      exact ⟨fun h => Or.inr ⟨hw, h⟩, fun h => h.elim le_of_lt And.right⟩
    · simp only [H, hw, ite_false, Set.mem_ofPred_eq, false_and, or_false]
  have hmeasO : MeasurableSet O := (Valuation.isOpen_integer (v := valuation F)).measurableSet
  have hmeasH : MeasurableSet H := by
    by_cases hw : w i < w j
    · simpa only [H, ite_eq_left hw] using hmeasO
    · simp only [H, ite_eq_right hw, smallBall_eq_preimage_integer hϖ]
      exact hmeasO.preimage (continuous_const.mul continuous_id).measurable
  have hfin : μ H ≠ ⊤ := by
    have hsub : H ⊆ O := fun c hc => ((hball c).mp hc).elim le_of_lt And.right
    exact ((measure_mono hsub).trans_lt
      (IsNonarchimedeanLocalField.isCompact_closedBall F 1).measure_lt_top).ne
  have hHmass : (μ.real H : ℂ) =
      (μ.real O : ℂ) * (if w i < w j then 1 else (q : ℂ)⁻¹) := by
    by_cases hw : w i < w j
    · simp only [H, ite_eq_left hw, mul_one]
    · simp only [H, O, ite_eq_right hw, measureReal_smallBall hϖ hq hord μ,
        Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast, mul_comm]
  have hIz : permutationInversions (m + 1) s = {(i, j)} :=
    permutationInversions_adjacentSwap hij.symm
  have hzAll (k l : Fin (m + 1)) (hkl : k < l) (hdes : s l < s k) :
      ‖((z k / z l : ℂˣ) : ℂ)‖ < 1 := by
    have h : (k, l) ∈ ({(i, j)} : Finset (Fin (m + 1) × Fin (m + 1))) :=
      hIz ▸ (mem_permutationInversions_iff _ _ (k, l)).mpr ⟨hkl, hdes⟩
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp (Finset.mem_singleton.mp h)
    exact hz
  let θ := ComplexSpherical.principalSeriesExponentCharacter hϖ hq z
  have hθ : PositiveSpherical.RootCondition F s (PositiveCharacter.normCharacter θ) := by
    intro k l hkl hdes
    have h := hzAll k l hkl hdes
    rw [← ComplexSpherical.rootValue_principalSeriesExponentCharacter hϖ hq z,
      ComplexSpherical.norm_rootValue] at h
    exact Units.val_lt_val.mp (NNReal.coe_lt_coe.mp h)
  have hψ : Integrable ψ μ := by
    let e := @MeasurableEquiv.funUnique (InversionRoot s) F
      (PositiveSpherical.simpleRootUnique hij.symm) _
    have hp : MeasurePreserving e (Measure.pi fun _ : InversionRoot s => μ) μ := by
      let : Unique (InversionRoot s) := PositiveSpherical.simpleRootUnique hij.symm
      convert measurePreserving_funUnique μ (InversionRoot s)
    apply (hp.integrable_comp_emb e.measurableEmbedding).mp
    have hInt := ComplexSpherical.integrable_intertwining_spherical hord μ s hθ (1 : G)
    have hφ : φ = ComplexSpherical.spherical hord θ :=
      funext (ComplexSpherical.sphericalSection_eq_spherical hϖ hq z hord)
    have he : ComplexSpherical.intertwiningIntegrand s (ComplexSpherical.spherical hord θ) 1 =
        ψ ∘ e := by
      funext X
      change ComplexSpherical.spherical hord θ ((P s)⁻¹ *
        ((inversionCoordinates (simpleReflection i j)).symm X).val * 1) = φ (g (e X))
      rw [PositiveSpherical.inversionCoordinates_symm_simpleReflection hij.symm, mul_one, hφ]
      rfl
    rwa [he] at hInt
  have hψvalue : (∫ c, ψ c ∂μ) =
      (μ.real O : ℂ) * ((1 - (q : ℂ)⁻¹ * a) / (1 - a)) := by
    have h := ComplexSpherical.intertwining_sphericalSection_at_one hϖ hq z hord μ s hzAll
    change ComplexSpherical.intertwining μ (simpleReflection i j) φ 1 = _ at h
    rw [ComplexSpherical.intertwining_simpleReflection μ hij.symm, hIz, Finset.prod_singleton,
      ComplexSpherical.gindikinKarpelevichFactor, PositiveSpherical.residueUnit_val,
      NNReal.coe_natCast, Complex.ofReal_natCast] at h
    have hqNat : q = LocalField.residueCardinality F := hq
    simpa only [← hqNat, φ, ψ, g, s, mul_one, O, a, htrans] using h
  have hfun (c : F) : value hϖ m f.val (g c * P w⁻¹) =
      x w * ψ c + H.indicator (fun _ => x (w * s) - x w) c := by
    rw [Set.indicator_apply, hball]
    simpa only [g, ψ, φ, x, s, simpleReflection] using simpleIntegrand hπ hϖ hq z hij f w c
  have hind : Integrable (H.indicator (fun _ => x (w * s) - x w)) μ :=
    (integrable_indicator_iff hmeasH).mpr (integrableOn_const hfin)
  change ComplexSpherical.intertwining μ (simpleReflection i j) (value hϖ m f.val) (P w⁻¹) = _
  rw [ComplexSpherical.intertwining_simpleReflection μ hij.symm]
  change (∫ c, value hϖ m f.val (g c * P w⁻¹) ∂μ) = _
  rw [funext hfun, integral_add (hψ.const_mul _) hind, integral_const_mul, hψvalue,
    integral_indicator_const _ hmeasH]
  change x w * ((μ.real O : ℂ) * _) + (μ.real H : ℂ) * _ = _
  rw [hHmass]
  simp only [s, simpleReflection, x, O, a]
  ring

end Langlands.BaseChange.CyclicPrincipalSeriesSimpleIntertwining

namespace Langlands.BaseChange

open CyclicPrincipalSeriesIwahoriCoordinates CyclicPrincipalSeriesSimpleIntertwining

universe u

/-- In the chamber of convergence the simple intertwining integral on an
Iwahori-fixed principal series is a linear combination of two Weyl coordinates. -/
def CyclicPrincipalSeriesSimpleIntertwiningStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [MeasurableSpace F] [BorelSpace F]
    (m : ℕ) {π : 𝒪[F]} (hπ : Irreducible π) {ϖ : Fˣ}
    (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ),
    FML.ord F (ϖ : F) = 1 →
    ∀ {q : ℕ} (hq : IsResidueCardinality (F := F) q) (z : Fin (m + 1) → ℂˣ)
      {i j : Fin (m + 1)}, j.val = i.val + 1 →
    ∀ (μ : Measure F) [μ.IsAddHaarMeasure],
    ‖((z i / z j : ℂˣ) : ℂ)‖ < 1 →
    let I := rotationParahoric hπ (BlockShape.singletons (m + 1))
    ∀ (f : fixedVectors (principalSeries hϖ m hq z) I.toSubgroup) (w : Equiv.Perm (Fin (m + 1))),
    let s := Equiv.swap i j
    let a : ℂ := (z i / z j : ℂˣ)
    let x := evaluate hπ (normalizedCharacter hϖ m hq z) f
    ComplexSpherical.intertwining μ s (value hϖ m f.val)
      (GeneralLinear.permutation (m + 1) F w⁻¹) =
      (μ.real ((valuation F).integer : Set F) : ℂ) *
        (((1 - (q : ℂ)⁻¹ * a) / (1 - a)) * x w +
          (if w i < w j then 1 else (q : ℂ)⁻¹) * (x (w * s) - x w))

theorem cyclicPrincipalSeriesSimpleIntertwining : CyclicPrincipalSeriesSimpleIntertwiningStatement :=
  fun _ _ _ _ _ _ _ _ _ hπ _ hϖ hord _ hq z _ _ hij μ _ hz f w =>
    simpleIntertwining hπ hϖ hq z hij hord μ hz f w

end Langlands.BaseChange
