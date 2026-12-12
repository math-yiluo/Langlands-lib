import Langlands.Analysis.Local.QuotientCompatibleScaling
import Langlands.Global.AdelesSecondCountable
import Langlands.Global.SimilitudeFiniteTraceTransport
import Langlands.Global.SimilitudeRationalSlice
import Langlands.Global.SimilitudeRealSliceHaar
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar
import Mathlib.RingTheory.SimpleRing.Basic

/-! # Common scaling of trace-compatible similitude covolumes -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Module Topology
open scoped Classical ENNReal NNReal

set_option autoImplicit false

namespace Langlands.Shimura.AlgebraInvolution

attribute [local instance] finiteAdelicBorel

private local instance {B : Type} [Ring B] [Algebra ℚ B] (σ : AlgebraInvolution ℚ B) :
    BorelSpace σ.FiniteAdelicPoints := ⟨rfl⟩

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]

/-- Scaling Haar measure scales the real trace density by the same factor. -/
theorem HasSliceTraceDensity.smul {σ : AlgebraInvolution ℚ B}
    {μ : Measure σ.realSlice} {c : ℝ} (h : σ.HasSliceTraceDensity μ c) (a : ℝ≥0) :
    σ.HasSliceTraceDensity (a • μ) ((a : ℝ) * c) := by
  intro b
  simpa only [Measure.coe_nnreal_smul_apply, ENNReal.toReal_mul, ENNReal.coe_toReal,
    mul_div_assoc, mul_assoc] using tendsto_const_nhds (x := (a : ℝ)) |>.mul (h b)

omit [Module.Finite ℚ B] in
/-- The finite trace volume scales by the square of the Haar factor. -/
theorem finiteCongruenceTraceVolume_smul (σ : AlgebraInvolution ℚ B)
    (μ : Measure σ.FiniteAdelicPoints) (a : ℝ≥0) {Λ : Subring B} {N : ℕ}
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι ℤ (σ.congruenceLieLattice Λ N)) :
    σ.finiteCongruenceTraceVolume (a • μ) b =
      (a : ℝ≥0∞) ^ 2 * σ.finiteCongruenceTraceVolume μ b := by
  simp only [finiteCongruenceTraceVolume, Measure.coe_nnreal_smul_apply, mul_pow, mul_assoc]

/-- Scaling the Haar factors of a slice product scales its Haar measure by their product. -/
theorem IsSliceProductHaar.eq_smul_of_factors {σ : AlgebraInvolution ℚ B}
    {μ₁ ρ₁ : Measure σ.realSlice} {μf ρf : Measure σ.FiniteAdelicPoints}
    {m n : Measure σ.SlicePoints} (hm : σ.IsSliceProductHaar μ₁ μf m)
    (hn : σ.IsSliceProductHaar ρ₁ ρf n) {a b : ℝ≥0}
    (hreal : ρ₁ = a • μ₁) (hfinite : ρf = b • μf) : n = (a * b) • m := by
  let : μ₁.IsHaarMeasure := hm.slice_haar
  let : μf.IsHaarMeasure := hm.finite_haar
  let : m.IsHaarMeasure := hm.haar
  let : n.IsHaarMeasure := hn.haar
  let : T2Space (σ.Points ℝ) := σ.points_t2Space ℝ
  let : LocallyCompactSpace (σ.Points ℝ) := σ.points_locallyCompactSpace ℝ
  let : LocallyCompactSpace σ.realSlice := σ.isClosed_realSlice.locallyCompactSpace
  let : T2Space σ.SlicePoints := σ.slicePoints_t2Space
  let : LocallyCompactSpace σ.SlicePoints := σ.slicePoints_locallyCompactSpace
  let : SecondCountableTopology (Global.FiniteAdeles ℚ) := Global.finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology (σ.Points ℝ) := KottwitzLocal.points_secondCountableTopology σ ℝ
  let : SecondCountableTopology σ.realSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (σ.realSlice : Set (σ.Points ℝ))
  let : SecondCountableTopology σ.FiniteAdelicPoints :=
    KottwitzLocal.points_secondCountableTopology σ (Global.FiniteAdeles ℚ)
  let : SecondCountableTopology σ.SlicePoints :=
    inferInstanceAs (SecondCountableTopology (σ.realSlice × σ.FiniteAdelicPoints))
  obtain ⟨S, hSc, hS⟩ := exists_compact_mem_nhds (1 : σ.realSlice)
  obtain ⟨T, hTc, hT⟩ := exists_compact_mem_nhds (1 : σ.FiniteAdelicPoints)
  let U : Set σ.SlicePoints := S ×ˢ T
  have hU : IsCompact U := hSc.prod hTc
  have hmU := hm.rectangle S T hSc.measurableSet hTc.measurableSet
  have hpos : m U ≠ 0 := by
    change m (S ×ˢ T) ≠ 0
    rw [hmU]
    exact mul_ne_zero (μ₁.measure_pos_of_mem_nhds hS).ne' (μf.measure_pos_of_mem_nhds hT).ne'
  let c := haarScalarFactor n m
  have hc : n = c • m := isMulLeftInvariant_eq_smul _ _
  have hUm : m U = μ₁ S * μf T := hmU
  have hcomp : (c : ℝ≥0∞) * m U = (↑(a * b) : ℝ≥0∞) * m U := calc
    _ = (c • m) U := rfl
    _ = n U := congrArg (fun μ : Measure σ.SlicePoints => μ U) hc.symm
    _ = ρ₁ S * ρf T := hn.rectangle S T hSc.measurableSet hTc.measurableSet
    _ = _ := by
      rw [hUm, hreal, hfinite]
      simp only [Measure.coe_nnreal_smul_apply, ENNReal.coe_mul]
      ac_rfl
  have hceq : c = a * b :=
    ENNReal.coe_injective ((ENNReal.mul_left_inj hpos hU.measure_lt_top.ne).mp hcomp)
  rw [hc, hceq]

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Global

open Shimura.AlgebraInvolution QuotientIntegration

attribute [local instance] finiteAdelicBorel
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private local instance {B : Type} [Ring B] [Algebra ℚ B] (σ : Shimura.AlgebraInvolution ℚ B) :
    BorelSpace σ.FiniteAdelicPoints := ⟨rfl⟩

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B]
variable {σ τ : Shimura.AlgebraInvolution ℚ B}

set_option maxHeartbeats 600000 in
/-- Finite trace compatibility holds at any full order once it holds at one full order. -/
theorem AreFiniteCongruenceTraceCompatible.change_order [Nontrivial B]
    {μ : Measure σ.FiniteAdelicPoints} {μ' : Measure τ.FiniteAdelicPoints}
    [μ.IsHaarMeasure] [μ'.IsHaarMeasure] {Λ Γ : Subring B}
    (h : AreFiniteCongruenceTraceCompatible σ τ μ μ' Λ)
    (hΛfg : Λ.toAddSubgroup.FG) (hΛspan : Submodule.span ℚ (Λ : Set B) = ⊤)
    (hΓfg : Γ.toAddSubgroup.FG) (hΓspan : Submodule.span ℚ (Γ : Set B) = ⊤) :
    AreFiniteCongruenceTraceCompatible σ τ μ μ' Γ := by
  obtain ⟨a, ha, hab⟩ := h
  obtain ⟨b, hb, hσ⟩ := similitudeCongruenceVolumeOrderIndependence B σ μ
    inferInstance Γ Λ hΓfg hΓspan hΛfg hΛspan
  obtain ⟨c, hc, hτ⟩ := similitudeCongruenceVolumeOrderIndependence B τ μ'
    inferInstance Λ Γ hΛfg hΛspan hΓfg hΓspan
  refine ⟨a * (b * c), Nat.mul_pos ha (Nat.mul_pos hb hc), ?_⟩
  intro N hN hdiv bΓ cΓ
  let : Module.IsTorsionFree ℤ B := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ B
  let : Module.Finite ℤ (σ.congruenceLieLattice Λ N) :=
    Module.Finite.of_fg (congruenceLieLattice_fg σ _ hΛfg hΛspan hN)
  let : Module.Finite ℤ (τ.congruenceLieLattice Λ N) :=
    Module.Finite.of_fg (congruenceLieLattice_fg τ _ hΛfg hΛspan hN)
  let bΛ := Module.finBasis ℤ (σ.congruenceLieLattice Λ N)
  let cΛ := Module.finBasis ℤ (τ.congruenceLieLattice Λ N)
  have haN := (dvd_mul_right a (b * c)).trans hdiv
  have hbN := (dvd_mul_right b c).trans ((dvd_mul_left (b * c) a).trans hdiv)
  have hcN := (dvd_mul_left c b).trans ((dvd_mul_left (b * c) a).trans hdiv)
  exact (hσ N hN hbN bΓ bΛ).trans ((hab N hN haN bΛ cΛ).trans (hτ N hN hcN cΛ cΓ))

set_option maxHeartbeats 600000 in
/-- Two trace-compatible pairs of Haar measures differ by a common positive scalar. -/
theorem AreTraceCompatible.exists_common_smul [IsSimpleRing B]
    {m n : Measure σ.SlicePoints} {m' n' : Measure τ.SlicePoints}
    (hm : AreTraceCompatible σ τ m m') (hn : AreTraceCompatible σ τ n n') :
    ∃ c : ℝ≥0, 0 < c ∧ n = c • m ∧ n' = c • m' := by
  obtain ⟨μ₁, μf, μ₁', μf', c, hm, hm', hd, hd', Λ, hΛ, hμ⟩ := hm
  obtain ⟨ρ₁, ρf, ρ₁', ρf', d, hn, hn', he, he', Γ, hΓ, hρ⟩ := hn
  let : μ₁.IsHaarMeasure := hm.slice_haar
  let : μ₁'.IsHaarMeasure := hm'.slice_haar
  let : ρ₁.IsHaarMeasure := hn.slice_haar
  let : ρ₁'.IsHaarMeasure := hn'.slice_haar
  let : μf.IsHaarMeasure := hm.finite_haar
  let : μf'.IsHaarMeasure := hm'.finite_haar
  let : ρf.IsHaarMeasure := hn.finite_haar
  let : ρf'.IsHaarMeasure := hn'.finite_haar
  have hc := hd.pos
  have hdpos := he.pos
  let a : ℝ≥0 := ⟨d / c, (div_pos hdpos hc).le⟩
  have hape : (a : ℝ) * c = d := div_mul_cancel₀ d hc.ne'
  have ha : 0 < a := div_pos hdpos hc
  let : (a • μ₁).IsHaarMeasure :=
    IsHaarMeasure.smul μ₁ (ENNReal.coe_ne_zero.mpr ha.ne') ENNReal.coe_ne_top
  let : (a • μ₁').IsHaarMeasure :=
    IsHaarMeasure.smul μ₁' (ENNReal.coe_ne_zero.mpr ha.ne') ENNReal.coe_ne_top
  have hscale : σ.HasSliceTraceDensity (a • μ₁) d := hape ▸ hd.smul a
  have hscale' : τ.HasSliceTraceDensity (a • μ₁') d := hape ▸ hd'.smul a
  have hreal : ρ₁ = a • μ₁ := hscale.haar_eq he
  have hreal' : ρ₁' = a • μ₁' := hscale'.haar_eq he'
  let : T2Space (FiniteAdeles ℚ) := Shimura.t2Space_finiteAdeles ℚ
  let : LocallyCompactSpace (FiniteAdeles ℚ) := finiteAdeles_locallyCompactSpace ℚ
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : LocallyCompactSpace σ.FiniteAdelicPoints := σ.points_locallyCompactSpace (FiniteAdeles ℚ)
  let : SecondCountableTopology σ.FiniteAdelicPoints :=
    Shimura.KottwitzLocal.points_secondCountableTopology σ (FiniteAdeles ℚ)
  let b := haarScalarFactor ρf μf
  have hb : 0 < b := haarScalarFactor_pos_of_isHaarMeasure _ _
  have hfinite : ρf = b • μf := isMulLeftInvariant_eq_smul _ _
  let : (b • μf').IsHaarMeasure :=
    IsHaarMeasure.smul μf' (ENNReal.coe_ne_zero.mpr hb.ne') ENNReal.coe_ne_top
  have hρΛ : AreFiniteCongruenceTraceCompatible σ τ ρf ρf' Λ :=
    AreFiniteCongruenceTraceCompatible.change_order hρ hΓ.fg hΓ.span hΛ.fg hΛ.span
  obtain ⟨p, hp, hμ⟩ := hμ
  obtain ⟨q, hq, hρΛ⟩ := hρΛ
  let N := p * q
  have hN : 0 < N := Nat.mul_pos hp hq
  let : Module.IsTorsionFree ℤ B := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ B
  let : Module.Finite ℤ (σ.congruenceLieLattice Λ N) :=
    Module.Finite.of_fg (congruenceLieLattice_fg σ _ hΛ.fg hΛ.span hN)
  let : Module.Finite ℤ (τ.congruenceLieLattice Λ N) :=
    Module.Finite.of_fg (congruenceLieLattice_fg τ _ hΛ.fg hΛ.span hN)
  let i := Module.finBasis ℤ (σ.congruenceLieLattice Λ N)
  let j := Module.finBasis ℤ (τ.congruenceLieLattice Λ N)
  have hfinite' : ρf' = b • μf' := by
    apply τ.haar_eq_of_finiteCongruenceTraceVolume_eq _ _ hΛ.fg hΛ.span hN.ne' j
    rw [← hρΛ N hN (dvd_mul_left q p) i j, hfinite, finiteCongruenceTraceVolume_smul,
      finiteCongruenceTraceVolume_smul]
    have h : σ.finiteCongruenceTraceVolume μf i = τ.finiteCongruenceTraceVolume μf' j :=
      hμ N hN (dvd_mul_right p q) i j
    rw [h]
  exact ⟨a * b, mul_pos ha hb, hm.eq_smul_of_factors hn hreal hfinite,
    hm'.eq_smul_of_factors hn' hreal' hfinite'⟩

private theorem sliceQuotient_eq_smul [Nontrivial B]
    {m n : Measure σ.SlicePoints} {ν η : Measure (LeftQuotient σ.rationalSliceSubgroup)}
    (hν : IsCompatible σ.rationalSliceSubgroup m Measure.count ν)
    (hη : IsCompatible σ.rationalSliceSubgroup n Measure.count η)
    {a : ℝ≥0} (ha : n = a • m) : η = a • ν := by
  let : LocallyCompactSpace σ.SlicePoints := σ.slicePoints_locallyCompactSpace
  let : DiscreteTopology σ.rationalSliceSubgroup :=
    SetLike.isDiscrete_iff_discreteTopology.mp σ.isDiscrete_rationalSliceSubgroup
  let : IsFiniteMeasureOnCompacts (Measure.count : Measure σ.rationalSliceSubgroup) :=
    ⟨fun _ hK => Measure.count_apply_lt_top.mpr hK.finite_of_discrete⟩
  let : (Measure.count : Measure σ.rationalSliceSubgroup).IsOpenPosMeasure :=
    ⟨fun _ _ hU => Measure.count_ne_zero hU⟩
  simpa only [one_smul] using hν.smul_eq_smul σ.isClosed_rationalSliceSubgroup hη ha
    (b := 1) (one_smul _ _).symm

/-- Equality of trace-compatible covolumes is independent of the chosen compatible pair. -/
theorem AreTraceCompatible.covolume_eq_iff [IsSimpleRing B]
    {m n : Measure σ.SlicePoints} {m' n' : Measure τ.SlicePoints}
    {ν η : Measure (LeftQuotient σ.rationalSliceSubgroup)}
    {ν' η' : Measure (LeftQuotient τ.rationalSliceSubgroup)}
    (hm : AreTraceCompatible σ τ m m') (hn : AreTraceCompatible σ τ n n')
    (hν : IsCompatible σ.rationalSliceSubgroup m Measure.count ν)
    (hν' : IsCompatible τ.rationalSliceSubgroup m' Measure.count ν')
    (hη : IsCompatible σ.rationalSliceSubgroup n Measure.count η)
    (hη' : IsCompatible τ.rationalSliceSubgroup n' Measure.count η') :
    η Set.univ = η' Set.univ ↔ ν Set.univ = ν' Set.univ := by
  obtain ⟨a, ha, h, h'⟩ := hm.exists_common_smul hn
  rw [sliceQuotient_eq_smul hν hη h, sliceQuotient_eq_smul hν' hη' h',
    Measure.coe_nnreal_smul_apply, Measure.coe_nnreal_smul_apply]
  exact ENNReal.mul_right_inj (ENNReal.coe_ne_zero.mpr ha.ne') ENNReal.coe_ne_top

/-- Two trace-compatible Haar measures for one involution agree. -/
theorem AreTraceCompatible.measure_eq [IsSimpleRing B]
    {m m' : Measure σ.SlicePoints} (hm : AreTraceCompatible σ σ m m') : m = m' := by
  obtain ⟨μ₁, μf, μ₁', μf', c, hm, hm', hd, hd', Λ, hΛ, N, hN, hvolume⟩ := hm
  let : μ₁.IsHaarMeasure := hm.slice_haar
  let : μ₁'.IsHaarMeasure := hm'.slice_haar
  let : μf.IsHaarMeasure := hm.finite_haar
  let : μf'.IsHaarMeasure := hm'.finite_haar
  have hreal : μ₁' = μ₁ := hd.haar_eq hd'
  let : Module.IsTorsionFree ℤ B := Module.IsTorsionFree.trans_faithfulSMul ℤ ℚ B
  let : Module.Finite ℤ (σ.congruenceLieLattice Λ N) :=
    Module.Finite.of_fg (congruenceLieLattice_fg σ _ hΛ.fg hΛ.span hN)
  let b := Module.finBasis ℤ (σ.congruenceLieLattice Λ N)
  have hfinite : μf' = μf :=
    σ.haar_eq_of_finiteCongruenceTraceVolume_eq μf μf' hΛ.fg hΛ.span hN.ne' b
      (hvolume N hN (dvd_refl N) b b).symm
  have h := hm.eq_smul_of_factors hm' (a := 1) (b := 1)
    (by simpa only [one_smul] using hreal) (by simpa only [one_smul] using hfinite)
  simpa only [one_mul, one_smul] using h.symm

/-- Counting quotient masses for equal involutions agree under trace compatibility. -/
theorem AreTraceCompatible.covolume_eq_of_involution_eq [IsSimpleRing B]
    {m : Measure σ.SlicePoints} {m' : Measure τ.SlicePoints}
    {ν : Measure (LeftQuotient σ.rationalSliceSubgroup)}
    {ν' : Measure (LeftQuotient τ.rationalSliceSubgroup)}
    (hm : AreTraceCompatible σ τ m m') (hστ : σ = τ)
    (hν : IsCompatible σ.rationalSliceSubgroup m Measure.count ν)
    (hν' : IsCompatible τ.rationalSliceSubgroup m' Measure.count ν') :
    ν Set.univ = ν' Set.univ := by
  subst τ
  have h := sliceQuotient_eq_smul hν hν' (a := 1)
    (by simpa only [one_smul] using hm.measure_eq.symm)
  have hν'ν : ν' = ν := by simpa only [one_smul] using h
  rw [hν'ν]

/-- A central Hermitian twist preserves the covolume for trace-compatible measures. -/
theorem AreTraceCompatible.covolume_eq_of_central_twist [IsSimpleRing B]
    {h : Bˣ} {hh : σ (h : B) = h} (hc : (h : B) ∈ Subring.center B)
    {m : Measure σ.SlicePoints} {m' : Measure (σ.hermitianTwist h hh).SlicePoints}
    {ν : Measure (LeftQuotient σ.rationalSliceSubgroup)}
    {ν' : Measure (LeftQuotient (σ.hermitianTwist h hh).rationalSliceSubgroup)}
    (hm : AreTraceCompatible σ (σ.hermitianTwist h hh) m m')
    (hν : IsCompatible σ.rationalSliceSubgroup m Measure.count ν)
    (hν' : IsCompatible (σ.hermitianTwist h hh).rationalSliceSubgroup m' Measure.count ν') :
    ν Set.univ = ν' Set.univ := by
  have hστ : σ.hermitianTwist h hh = σ := ext_of_apply_eq fun x => by
    rw [hermitianTwist_apply, mul_assoc, Subring.mem_center_iff.mp hc (σ x),
      ← mul_assoc, Units.inv_mul, one_mul]
  exact hm.covolume_eq_of_involution_eq hστ.symm hν hν'

/-- A trace-compatible choice of Haar measures with equal rational quotient masses. -/
def HasEqualTraceCovolumes (σ τ : Shimura.AlgebraInvolution ℚ B) : Prop :=
  ∃ (m : Measure σ.SlicePoints) (m' : Measure τ.SlicePoints)
    (ν : Measure (LeftQuotient σ.rationalSliceSubgroup))
    (ν' : Measure (LeftQuotient τ.rationalSliceSubgroup)),
    AreTraceCompatible σ τ m m' ∧
      IsCompatible σ.rationalSliceSubgroup m Measure.count ν ∧
      IsCompatible τ.rationalSliceSubgroup m' Measure.count ν' ∧
      ν Set.univ = ν' Set.univ

/-- Equality for one trace-compatible pair implies equality for every such pair. -/
theorem HasEqualTraceCovolumes.covolume_eq [IsSimpleRing B]
    (h : HasEqualTraceCovolumes σ τ)
    {m : Measure σ.SlicePoints} {m' : Measure τ.SlicePoints}
    {ν : Measure (LeftQuotient σ.rationalSliceSubgroup)}
    {ν' : Measure (LeftQuotient τ.rationalSliceSubgroup)}
    (hm : AreTraceCompatible σ τ m m')
    (hν : IsCompatible σ.rationalSliceSubgroup m Measure.count ν)
    (hν' : IsCompatible τ.rationalSliceSubgroup m' Measure.count ν') :
    ν Set.univ = ν' Set.univ := by
  obtain ⟨_, _, _, _, hn, hη, hη', he⟩ := h
  exact (hn.covolume_eq_iff hm hη hη' hν hν').mpr he

end Langlands.Global
