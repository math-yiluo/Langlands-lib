import Langlands.Stabilization.Elliptic.AdelicVolume
import Langlands.Global.AdelicFiniteVolumeProof
import Langlands.Global.AdelicLogSection
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Rational.CharacterLatticeProof

/-! # Haar decompositions and covolumes on the norm-one rational quotient -/

noncomputable section

namespace Langlands.Stabilization.Elliptic

open _root_.CategoryTheory _root_.AlgebraicGeometry MeasureTheory
open Global Global.AdelicGroupPoints GroupScheme
open scoped CategoryTheory.MonObj ENNReal NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace AdelicVolumeProof

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- A continuous section of the character logarithm in the coordinates of an integral basis. -/
structure LogChart (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) where
  rank : ℕ
  basis : Module.Basis (Fin rank) ℤ (rationalCharacters G)
  lift : (Fin rank → ℝ) → AdelicGroupPoints F G
  continuous : Continuous lift
  coordinates : ∀ v i, dualEval F G (basis i) (characterLog F G (lift v)) = v i

/-- The coordinate change between two integral bases, on real coordinate vectors. -/
def basisChange {r r' : ℕ} (b : Module.Basis (Fin r) ℤ (rationalCharacters G))
    (b' : Module.Basis (Fin r') ℤ (rationalCharacters G)) (v : Fin r → ℝ) : Fin r' → ℝ :=
  fun j => ∑ i, (b.repr (b' j) i : ℝ) * v i

theorem continuous_basisChange {r r' : ℕ} (b : Module.Basis (Fin r) ℤ (rationalCharacters G))
    (b' : Module.Basis (Fin r') ℤ (rationalCharacters G)) : Continuous (basisChange b b') :=
  continuous_pi fun _ => continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

/-- Two integral bases have the same cardinality and an integral change of basis of
determinant `±1`; Lebesgue measure is invariant under the resulting affine maps. -/
theorem volume_basisChange {r r' : ℕ} (b : Module.Basis (Fin r) ℤ (rationalCharacters G))
    (b' : Module.Basis (Fin r') ℤ (rationalCharacters G)) (a : Fin r' → ℝ)
    (B : Set (Fin r' → ℝ)) :
    volume {v : Fin r → ℝ | a + basisChange b b' v ∈ B} = volume B := by
  obtain rfl : r = r' := by simpa using Fintype.card_congr (b.indexEquiv b')
  let M : Matrix (Fin r) (Fin r) ℝ := fun j i => (b.repr (b' j) i : ℝ)
  have hset : {v : Fin r → ℝ | a + basisChange b b' v ∈ B} =
      Matrix.toLin' M ⁻¹' ((fun x => a + x) ⁻¹' B) := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Matrix.toLin'_apply]
    rfl
  have hM : M = ((b.toMatrix b').transpose).map (Int.castRingHom ℝ) := by
    ext j i
    simp [M, Module.Basis.toMatrix_apply]
  have hunit : (b.toMatrix b').det * (b'.toMatrix b).det = 1 := by
    rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
  have hdet : |M.det| = 1 := by
    rw [hM, ← RingHom.mapMatrix_apply, ← RingHom.map_det, Matrix.det_transpose]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hunit with h | h <;> simp [h]
  have hne : LinearMap.det (Matrix.toLin' M) ≠ 0 := by
    rw [LinearMap.det_toLin']
    intro h
    simp [h] at hdet
  rw [hset, MeasureTheory.Measure.addHaar_preimage_linearMap _ hne, LinearMap.det_toLin',
    abs_inv, hdet, inv_one, ENNReal.ofReal_one, one_mul, measure_preimage_add]

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

namespace LogChart

variable (C : LogChart F G)

/-- The coordinates of the character logarithm in the basis of the chart. -/
def coords (g : AdelicGroupPoints F G) : Fin C.rank → ℝ :=
  fun i => characterLog F G g (C.basis i)

theorem continuous_coords : Continuous C.coords :=
  continuous_pi fun i => continuous_characterLog_eval F G (C.basis i)

theorem coords_mul (g h : AdelicGroupPoints F G) :
    C.coords (g * h) = C.coords g + C.coords h := by
  funext i
  simp only [coords, characterLog_mul]
  rfl

theorem coords_one : C.coords 1 = 0 := by
  funext i
  simp only [coords, characterLog_one]
  rfl

theorem coords_inv (g : AdelicGroupPoints F G) : C.coords g⁻¹ = -C.coords g := by
  have h := C.coords_mul g⁻¹ g
  rw [inv_mul_cancel, coords_one] at h
  exact (neg_eq_of_add_eq_zero_left h.symm).symm

theorem coords_lift (v : Fin C.rank → ℝ) : C.coords (C.lift v) = v :=
  funext (C.coordinates v)

theorem coords_normOne (h : normOneSubgroup F G) : C.coords h = 0 := by
  funext i
  simp only [coords, (characterLog_eq_zero_iff F G _).mpr h.2]
  rfl

/-- A character logarithm is determined by its coordinates. -/
theorem characterLog_eq_sum (g : AdelicGroupPoints F G) (χ : rationalCharacters G) :
    characterLog F G g χ = ∑ i, (C.basis.repr χ i : ℝ) * C.coords g i := by
  let φ : rationalCharacters G →+ ℝ := characterLog F G g
  have hχ := C.basis.sum_repr χ
  change φ χ = ∑ i, (C.basis.repr χ i : ℝ) * φ (C.basis i)
  conv_lhs => rw [← hχ]
  rw [map_sum]
  simp only [map_zsmul, zsmul_eq_mul]

theorem mem_normOne_of_coords_eq_zero {g : AdelicGroupPoints F G} (h : C.coords g = 0) :
    g ∈ normOneSubgroup F G := by
  rw [← characterLog_eq_zero_iff]
  apply AddMonoidHom.ext
  intro χ
  rw [C.characterLog_eq_sum g χ, h]
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero]
  rfl

/-- The norm-one factor of an adelic point relative to the section of the chart. -/
def normPart (g : AdelicGroupPoints F G) : normOneSubgroup F G :=
  ⟨(C.lift (C.coords g))⁻¹ * g, C.mem_normOne_of_coords_eq_zero (by
    rw [C.coords_mul, C.coords_inv, C.coords_lift, neg_add_cancel])⟩

theorem continuous_normPart : Continuous C.normPart :=
  Continuous.subtype_mk ((C.continuous.comp C.continuous_coords).inv.mul continuous_id) _

theorem coords_lift_mul (v : Fin C.rank → ℝ) (h : normOneSubgroup F G) :
    C.coords (C.lift v * h.val) = v := by
  rw [C.coords_mul, C.coords_lift, C.coords_normOne, add_zero]

/-- Multiplication `(v, h) ↦ s(v) h` is a homeomorphism onto the adelic group. -/
def chart : (Fin C.rank → ℝ) × normOneSubgroup F G ≃ₜ AdelicGroupPoints F G where
  toFun p := C.lift p.1 * p.2.val
  invFun g := (C.coords g, C.normPart g)
  left_inv p := by
    obtain ⟨v, h⟩ := p
    refine Prod.ext (C.coords_lift_mul v h) (Subtype.ext ?_)
    change (C.lift (C.coords (C.lift v * h.val)))⁻¹ * (C.lift v * h.val) = h.val
    rw [C.coords_lift_mul, inv_mul_cancel_left]
  right_inv g := by
    change C.lift (C.coords g) * ((C.lift (C.coords g))⁻¹ * g) = g
    rw [mul_inv_cancel_left]
  continuous_toFun := (C.continuous.comp continuous_fst).mul
    (continuous_subtype_val.comp continuous_snd)
  continuous_invFun := C.continuous_coords.prodMk C.continuous_normPart

@[simp] theorem chart_apply (p : (Fin C.rank → ℝ) × normOneSubgroup F G) :
    C.chart p = C.lift p.1 * p.2.val := rfl

@[simp] theorem chart_symm_apply (g : AdelicGroupPoints F G) :
    C.chart.symm g = (C.coords g, C.normPart g) := rfl

/-- The coordinates in a second chart of the section of a first chart. -/
theorem coords_lift_eq (D : LogChart F G) (v : Fin C.rank → ℝ) :
    D.coords (C.lift v) = basisChange C.basis D.basis v := by
  funext j
  change characterLog F G (C.lift v) (D.basis j) = _
  rw [C.characterLog_eq_sum, C.coords_lift]
  rfl

end LogChart

open LogChart

/-- **Product formula.** Push Lebesgue measure times a left invariant measure on the norm-one
group through the chart `C`. The left translate by `g` of the set of points whose
`D`-coordinates lie in `B` and whose `D`-norm-one factor lies in `A` has mass
`vol(B) ν(A)`. -/
theorem map_chart_preimage (C D : LogChart F G) (ν : Measure (normOneSubgroup F G)) [SFinite ν]
    [ν.IsMulLeftInvariant] (g : AdelicGroupPoints F G) {B : Set (Fin D.rank → ℝ)}
    {A : Set (normOneSubgroup F G)} (hB : MeasurableSet B) (hA : MeasurableSet A) :
    ((volume : Measure (Fin C.rank → ℝ)).prod ν).map C.chart
      {x | D.chart.symm (g * x) ∈ B ×ˢ A} = volume B * ν A := by
  have hS : MeasurableSet {x | D.chart.symm (g * x) ∈ B ×ˢ A} :=
    (hB.prod hA).preimage (D.chart.symm.continuous.measurable.comp (measurable_const_mul g))
  rw [Measure.map_apply C.chart.continuous.measurable hS,
    Measure.prod_apply (C.chart.continuous.measurable hS)]
  have hslice : ∀ v : Fin C.rank → ℝ,
      ν (Prod.mk v ⁻¹' (C.chart ⁻¹' {x | D.chart.symm (g * x) ∈ B ×ˢ A})) =
        {v | D.coords g + basisChange C.basis D.basis v ∈ B}.indicator (fun _ => ν A) v := by
    intro v
    have hco : ∀ h : normOneSubgroup F G,
        D.coords (g * (C.lift v * h.val)) = D.coords g + basisChange C.basis D.basis v := by
      intro h
      rw [D.coords_mul, D.coords_mul, D.coords_normOne, C.coords_lift_eq D, add_zero]
    have hk : (D.lift (D.coords g + basisChange C.basis D.basis v))⁻¹ * (g * C.lift v) ∈
        normOneSubgroup F G := by
      apply D.mem_normOne_of_coords_eq_zero
      rw [D.coords_mul, D.coords_inv, D.coords_lift, D.coords_mul, C.coords_lift_eq D,
        neg_add_cancel]
    let k : normOneSubgroup F G := ⟨_, hk⟩
    have hnp : ∀ h : normOneSubgroup F G, D.normPart (g * (C.lift v * h.val)) = k * h := by
      intro h
      apply Subtype.ext
      change (D.lift (D.coords (g * (C.lift v * h.val))))⁻¹ * (g * (C.lift v * h.val)) =
        (D.lift (D.coords g + basisChange C.basis D.basis v))⁻¹ * (g * C.lift v) * h.val
      rw [hco]
      group
    by_cases hc : D.coords g + basisChange C.basis D.basis v ∈ B
    · rw [Set.indicator_of_mem
        (show v ∈ {v | D.coords g + basisChange C.basis D.basis v ∈ B} from hc)]
      have hpre : Prod.mk v ⁻¹' (C.chart ⁻¹' {x | D.chart.symm (g * x) ∈ B ×ˢ A}) =
          (fun h => k * h) ⁻¹' A := by
        ext h
        change (D.coords (g * (C.lift v * h.val)) ∈ B ∧
          D.normPart (g * (C.lift v * h.val)) ∈ A) ↔ k * h ∈ A
        rw [hco, hnp]
        exact ⟨fun h' => h'.2, fun h' => ⟨hc, h'⟩⟩
      rw [hpre, measure_preimage_mul]
    · rw [Set.indicator_of_notMem
        (show v ∉ {v | D.coords g + basisChange C.basis D.basis v ∈ B} from hc)]
      have hpre : Prod.mk v ⁻¹' (C.chart ⁻¹' {x | D.chart.symm (g * x) ∈ B ×ˢ A}) = ∅ := by
        ext h
        change (D.coords (g * (C.lift v * h.val)) ∈ B ∧
          D.normPart (g * (C.lift v * h.val)) ∈ A) ↔ False
        rw [hco]
        exact ⟨fun h' => hc h'.1, False.elim⟩
      rw [hpre, measure_empty]
  simp_rw [hslice]
  have hmeas : MeasurableSet {v | D.coords g + basisChange C.basis D.basis v ∈ B} :=
    hB.preimage (continuous_const.add (continuous_basisChange C.basis D.basis)).measurable
  rw [lintegral_indicator_const hmeas, volume_basisChange, mul_comm]

/-- The chart measure is left invariant. -/
theorem isMulLeftInvariant_map_chart (C : LogChart F G) (ν : Measure (normOneSubgroup F G))
    [SigmaFinite ν] [ν.IsMulLeftInvariant] :
    (((volume : Measure (Fin C.rank → ℝ)).prod ν).map C.chart).IsMulLeftInvariant := by
  constructor
  intro g
  set P := (volume : Measure (Fin C.rank → ℝ)).prod ν
  have hP : P = (Measure.map (g * ·) (P.map C.chart)).map C.chart.symm := by
    apply Measure.prod_eq
    intro B A hB hA
    rw [Measure.map_apply C.chart.symm.continuous.measurable (hB.prod hA),
      Measure.map_apply (measurable_const_mul g)
        (C.chart.symm.continuous.measurable (hB.prod hA))]
    exact map_chart_preimage C C ν g hB hA
  calc Measure.map (g * ·) (P.map C.chart)
      = ((Measure.map (g * ·) (P.map C.chart)).map C.chart.symm).map C.chart := by
        rw [Measure.map_map C.chart.continuous.measurable C.chart.symm.continuous.measurable,
          Homeomorph.self_comp_symm, Measure.map_id]
    _ = P.map C.chart := by rw [← hP]

/-- The chart of an adelic volume datum. -/
def _root_.Langlands.Stabilization.Elliptic.AdelicVolume.toChart (m : AdelicVolume F G) :
    LogChart F G :=
  ⟨m.rank, m.basis, m.lift, m.continuous, m.coordinates⟩

/-- The norm-one measure of an adelic volume datum is a Haar measure. -/
local instance isHaarMeasure_normOne (m : AdelicVolume F G) : m.normOne.IsHaarMeasure :=
  m.haarOne

/-- Every chart computes the full measure of an adelic volume datum on product sets. -/
theorem full_apply (m : AdelicVolume F G) (D : LogChart F G) {B : Set (Fin D.rank → ℝ)}
    {A : Set (normOneSubgroup F G)} (hB : MeasurableSet B) (hA : MeasurableSet A) :
    m.full {x | D.chart.symm x ∈ B ×ˢ A} = volume B * m.normOne A := by
  have h := map_chart_preimage m.toChart D m.normOne 1 hB hA
  simp only [one_mul] at h
  rw [m.product]
  exact h

theorem volume_unitCube (r : ℕ) : volume (Set.Icc (0 : Fin r → ℝ) 1) = 1 := by
  simp [Real.volume_Icc_pi]

/-- A scaling of full measures scales the norm-one measures by the same factor. -/
theorem normOne_eq_smul (m n : AdelicVolume F G) (a : ℝ≥0∞) (h : n.full = a • m.full) :
    n.normOne = a • m.normOne := by
  ext A hA
  have hB : MeasurableSet (Set.Icc (0 : Fin n.rank → ℝ) 1) := measurableSet_Icc
  have h1 := full_apply n n.toChart hB hA
  have h2 := full_apply m n.toChart hB hA
  rw [volume_unitCube, one_mul] at h1 h2
  rw [Measure.smul_apply, ← h1, ← h2, h, Measure.smul_apply, smul_eq_mul]

theorem quotient_eq_smul (m n : AdelicVolume F G) (a : ℝ≥0∞) (h : n.normOne = a • m.normOne) :
    n.quotient = a • m.quotient := by
  unfold AdelicVolume.quotient LeftCosetSpace.discreteQuotientMeasure
  rw [h, LeftCosetSpace.quotientMeasure_smul]

theorem covolume_eq_smul (m n : AdelicVolume F G) (a : ℝ≥0∞) (h : n.full = a • m.full) :
    n.covolume = a.toReal * m.covolume := by
  unfold AdelicVolume.covolume
  rw [quotient_eq_smul m n a (normOne_eq_smul m n a h), measureReal_ennreal_smul_apply]

/-- The quotient measure is a multiple of the norm-one Haar quotient measure. -/
theorem quotient_eq_haarScalarFactor (m : AdelicVolume F G) :
    m.quotient = (Measure.haarScalarFactor m.normOne Measure.haar : ℝ≥0∞) •
      normOneRationalQuotientHaarMeasure F G := by
  have h := Measure.isMulLeftInvariant_eq_smul m.normOne
    (Measure.haar : Measure (normOneSubgroup F G))
  unfold AdelicVolume.quotient normOneRationalQuotientHaarMeasure
    LeftCosetSpace.haarQuotientMeasure LeftCosetSpace.discreteQuotientMeasure
  conv_lhs => rw [h]
  rw [← Measure.coe_nnreal_smul, LeftCosetSpace.quotientMeasure_smul]

theorem haarScalarFactor_ne_zero (m : AdelicVolume F G) :
    Measure.haarScalarFactor m.normOne (Measure.haar : Measure (normOneSubgroup F G)) ≠ 0 := by
  exact (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne'

theorem isFiniteMeasure_quotient (hG : IsConnectedReductive G) (m : AdelicVolume F G) :
    IsFiniteMeasure m.quotient := by
  have := connectedReductiveFiniteVolume F G hG
  rw [quotient_eq_haarScalarFactor, Measure.coe_nnreal_smul]
  infer_instance

theorem covolume_pos (hG : IsConnectedReductive G) (m : AdelicVolume F G) :
    0 < m.covolume := by
  have := connectedReductiveFiniteVolume F G hG
  unfold AdelicVolume.covolume
  rw [quotient_eq_haarScalarFactor, measureReal_ennreal_smul_apply, ENNReal.coe_toReal]
  refine mul_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (haarScalarFactor_ne_zero m))) ?_
  exact ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr
    (normOneRationalQuotientHaarMeasure_ne_zero F G)) (measure_ne_top _ _)

theorem scaling (hG : IsConnectedReductive G) (m n : AdelicVolume F G) (c : ℝ) (hc : 0 < c) :
    n.full = ENNReal.ofReal c • m.full ↔ n.covolume = c * m.covolume := by
  constructor
  · intro h
    rw [covolume_eq_smul m n _ h, ENNReal.toReal_ofReal hc.le]
  · intro h
    have := m.haar
    have := n.haar
    have hu := Measure.isMulLeftInvariant_eq_smul n.full m.full
    set κ := Measure.haarScalarFactor n.full m.full
    have h' : n.full = (κ : ℝ≥0∞) • m.full := by rw [Measure.coe_nnreal_smul]; exact hu
    have hcov := covolume_eq_smul m n _ h'
    rw [ENNReal.coe_toReal, h] at hcov
    have hκ : (κ : ℝ) = c := (mul_right_cancel₀ (covolume_pos hG m).ne' hcov).symm
    rw [h', ← hκ, ENNReal.ofReal_coe_nnreal]

/-- The coordinate functional with prescribed values on a basis. -/
def coordinateFunctional {r : ℕ} (b : Module.Basis (Fin r) ℤ (rationalCharacters G))
    (v : Fin r → ℝ) : RealCharacterDual F G :=
  AddMonoidHom.mk' (fun χ => ∑ i, (b.repr χ i : ℝ) * v i) (by
    intro χ ψ
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, Int.cast_add, add_mul,
      Finset.sum_add_distrib])

theorem coordinateFunctional_basis {r : ℕ} (b : Module.Basis (Fin r) ℤ (rationalCharacters G))
    (v : Fin r → ℝ) (i : Fin r) : coordinateFunctional (F := F) b v (b i) = v i := by
  change ∑ j, (b.repr (b i) j : ℝ) * v j = v i
  simp [Module.Basis.repr_self, Finsupp.single_apply]

theorem continuous_coordinateFunctional {r : ℕ}
    (b : Module.Basis (Fin r) ℤ (rationalCharacters G)) :
    Continuous (coordinateFunctional (F := F) b) := by
  apply continuous_induced_rng.mpr
  show Continuous fun (v : Fin r → ℝ) (χ : rationalCharacters G) =>
    ∑ i, ((b.repr χ i : ℤ) : ℝ) * v i
  exact continuous_pi fun χ =>
    continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

/-- A connected reductive group has a chart: a continuous section of the logarithm through the
positive points of a split component, in the coordinates of an integral basis. -/
theorem exists_chart (hG : IsConnectedReductive G) : Nonempty (LogChart F G) := by
  obtain ⟨A, i, hs⟩ := exists_isSplitComponent G
  obtain ⟨I, hI, ⟨e⟩⟩ := hs.1.1.1
  have := Fintype.ofFinite I
  have := characterRestrictionFiniteIndexStatement F G hG A i hs
  have hi := characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter
    hG hs
  obtain ⟨hfree, hfin⟩ := rationalCharacterLattice F G hG
  let b := Module.finBasis ℤ (rationalCharacters G)
  let s := PositiveRealTorus.logSection F G A i hi I e
  refine ⟨⟨_, b, fun v => s (Multiplicative.ofAdd (coordinateFunctional b v)),
    s.continuous.comp (continuous_ofAdd.comp (continuous_coordinateFunctional b)), ?_⟩⟩
  intro v j
  have hlog : characterLog F G (s (Multiplicative.ofAdd (coordinateFunctional b v))) =
      coordinateFunctional b v :=
    congrArg Multiplicative.toAdd (PositiveRealTorus.characterLogHom_logSection F G A i hi I e _)
  change characterLog F G (s (Multiplicative.ofAdd (coordinateFunctional b v))) (b j) = v j
  rw [hlog, coordinateFunctional_basis]

/-- Every Haar measure on the adelic group has a decomposition. -/
theorem exists_adelicVolume (hG : IsConnectedReductive G)
    (dg : Measure (AdelicGroupPoints F G)) [dg.IsHaarMeasure] :
    ∃ m : AdelicVolume F G, m.full = dg := by
  obtain ⟨C⟩ := exists_chart hG
  let ν : Measure (normOneSubgroup F G) := Measure.haar
  set P := (volume : Measure (Fin C.rank → ℝ)).prod ν
  set mu := P.map C.chart
  have : mu.IsMulLeftInvariant := isMulLeftInvariant_map_chart C ν
  have : IsFiniteMeasureOnCompacts mu := Measure.IsFiniteMeasureOnCompacts.map P C.chart
  have hu := Measure.isMulLeftInvariant_eq_smul mu dg
  set κ := Measure.haarScalarFactor mu dg
  have hκ : κ ≠ 0 := by
    intro h0
    have hB : MeasurableSet (Set.Icc (0 : Fin C.rank → ℝ) 1) := measurableSet_Icc
    have h1 := map_chart_preimage C C ν 1 hB MeasurableSet.univ
    rw [volume_unitCube, one_mul] at h1
    have hz : mu = 0 := by rw [hu, h0, zero_smul]
    have hν : ν Set.univ ≠ 0 := Measure.measure_univ_ne_zero.mpr (NeZero.ne ν)
    apply hν
    rw [← h1]
    change mu _ = 0
    rw [hz, Measure.coe_zero, Pi.zero_apply]
  have : (κ⁻¹ • ν).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul _ (inv_ne_zero hκ)
  refine ⟨⟨dg, inferInstance, κ⁻¹ • ν, inferInstance, C.rank, C.basis, C.lift, C.continuous,
    C.coordinates, ?_⟩, rfl⟩
  have hdg : dg = κ⁻¹ • mu := by
    rw [hu, smul_smul, inv_mul_cancel₀ hκ, one_smul]
  rw [hdg, Measure.prod_smul_right, Measure.map_smul]
  · rfl
  · exact C.chart.continuous.measurable.aemeasurable

end AdelicVolumeProof

open AdelicVolumeProof

/-- **Haar decompositions and covolumes.** For a connected reductive group over a number field,
every Haar measure decomposes in logarithmic character coordinates, the norm-one rational
quotient has finite positive mass, full measures scale exactly as masses do, and every positive
mass occurs. -/
theorem adelicVolume : AdelicVolumeStatement := by
  intro F _ _ G hG
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  have : LocallyOfFiniteType G.X.hom := inferInstance
  refine ⟨fun dg hdg => exists_adelicVolume hG dg, fun m =>
    ⟨isFiniteMeasure_quotient hG m, covolume_pos hG m⟩, fun m n c hc => scaling hG m n c hc, ?_⟩
  intro v hv
  obtain ⟨m, hm⟩ := exists_adelicVolume hG (Measure.haar : Measure (AdelicGroupPoints F G))
  have hpos := covolume_pos hG m
  set c := v / m.covolume
  have hc : 0 < c := div_pos hv hpos
  have : (ENNReal.ofReal c • m.full).IsHaarMeasure := by
    have := m.haar
    exact Measure.IsHaarMeasure.smul _ (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top
  obtain ⟨n, hn⟩ := exists_adelicVolume hG (ENNReal.ofReal c • m.full)
  refine ⟨n, ?_⟩
  rw [(scaling hG m n c hc).mp hn]
  exact div_mul_cancel₀ v hpos.ne'

end Langlands.Stabilization.Elliptic
