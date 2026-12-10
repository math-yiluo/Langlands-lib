import Langlands.Analysis.Local.CompactFactorCountCovolume
import Langlands.Global.SimilitudeRationalSlice
import Langlands.Shimura.PEL.HarrisKottwitzRegularGeometricSide
import Langlands.Shimura.PEL.HarrisRegularEllipticSliceCentralizer
import Langlands.Shimura.Unitary.HarrisLevelFreeSmall
import Langlands.Shimura.Unitary.KottwitzSplitChartTangentHaar

/-! # Real and finite factors of the counting covolume -/

noncomputable section

open NumberField MeasureTheory Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzReal
open Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicBorel

private local instance {B : Type} [Ring B] [Algebra ℚ B] (τ : AlgebraInvolution ℚ B) :
    BorelSpace τ.FiniteAdelicPoints := ⟨rfl⟩

/-- For a compact real slice, the counting-normalized covolume in the adelic
slice is the real mass times the counting-normalized finite covolume. -/
abbrev SliceCovolumeFactorizationStatement : Prop :=
  ∀ {B : Type} [Ring B] [Nontrivial B] [Algebra ℚ B] [Module.Finite ℚ B]
    (τ : AlgebraInvolution ℚ B) [CompactSpace τ.realSlice]
    (μR : Measure τ.realSlice) (μF : Measure τ.FiniteAdelicPoints)
    [IsFiniteMeasureOnCompacts μR] [IsFiniteMeasureOnCompacts μF]
    (ν : Measure (LeftQuotient τ.rationalSliceSubgroup))
    (Q : FiniteCentralizerQuotient τ μF),
    IsCompatible τ.rationalSliceSubgroup (sliceProductMeasure τ μR μF) Measure.count ν →
    ν Set.univ = μR Set.univ * Q.measure Set.univ

theorem sliceCovolumeFactorization : SliceCovolumeFactorizationStatement := by
  intro B _ _ _ _ τ _ μR μF _ _ ν Q hν
  let : T2Space (τ.Points ℝ) := τ.points_t2Space ℝ
  let : SecondCountableTopology (τ.Points ℝ) := KottwitzLocal.points_secondCountableTopology τ ℝ
  let : SecondCountableTopology τ.realSlice :=
    TopologicalSpace.Subtype.secondCountableTopology (τ.realSlice : Set (τ.Points ℝ))
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology τ.FiniteAdelicPoints :=
    KottwitzLocal.points_secondCountableTopology τ (FiniteAdeles ℚ)
  let e : τ.SlicePoints ≃ₜ* τ.realSlice × τ.FiniteAdelicPoints := ContinuousMulEquiv.refl _
  let Λ := τ.rationalSliceSubgroup.map e.toMonoidHom
  let d := e.toMonoidHom.comp τ.rationalSlicePoint
  have hrange : Λ = d.range := by
    ext x
    rw [Subgroup.mem_map]
    exact ⟨fun ⟨_, ⟨y, rfl⟩, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨_, ⟨y, rfl⟩, hy⟩⟩
  let : DiscreteTopology Λ := SetLike.isDiscrete_iff_discreteTopology.mp
    (show IsDiscrete (e '' (τ.rationalSliceSubgroup : Set τ.SlicePoints)) from
      τ.isDiscrete_rationalSliceSubgroup.image e.toHomeomorph.isEmbedding.isInducing)
  let v : Langlands.Global.FinitePlace ℚ := Rat.HeightOneSpectrum.primesEquiv.symm ⟨2, Nat.prime_two⟩
  let : Nontrivial (FiniteAdeles ℚ) := (finiteEvaluation v).toRingHom.domain_nontrivial
  have hinj : Function.Injective (fun x : Λ => x.val.2) := by
    intro x y h
    change x.val.2 = y.val.2 at h
    have hx : x.val ∈ d.range := hrange ▸ x.property
    have hy : y.val ∈ d.range := hrange ▸ y.property
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    apply Subtype.ext
    rw [← ha, ← hb] at h ⊢
    exact congrArg d (τ.diagonalPoints_injective (FiniteAdeles ℚ) h)
  let Δ := Λ.map (MonoidHom.snd τ.realSlice τ.FiniteAdelicPoints)
  have hΔ : Δ = τ.finiteAdelicDiagonal.range := by
    ext x
    change x ∈ Λ.map (MonoidHom.snd τ.realSlice τ.FiniteAdelicPoints) ↔ _
    rw [Subgroup.mem_map, hrange]
    exact ⟨fun ⟨_, ⟨y, rfl⟩, hy⟩ => ⟨y, hy⟩, fun ⟨y, hy⟩ => ⟨d y, ⟨y, rfl⟩, hy⟩⟩
  have hproduct : (sliceProductMeasure τ μR μF).map e = μR.prod μF := by
    have he : Measurable (e : τ.SlicePoints → τ.realSlice × τ.FiniteAdelicPoints) :=
      e.continuous.measurable
    have hes : Measurable (e.symm : τ.realSlice × τ.FiniteAdelicPoints → τ.SlicePoints) :=
      e.symm.continuous.measurable
    change ((μR.prod μF).map e.symm).map e = _
    rw [Measure.map_map he hes,
      show (e : τ.SlicePoints → _) ∘ e.symm = id from funext e.apply_symm_apply, Measure.map_id]
  let q := LeftCosetSpace.congrHomeomorph τ.rationalSliceSubgroup Λ e rfl
  have hq : IsCompatible Λ (μR.prod μF) Measure.count (ν.map q) := by
    rw [← hproduct]
    exact isCompatible_map_count e rfl _ ν hν
  have hmass (νF : Measure (LeftQuotient Δ))
      (hνF : IsCompatible Δ μF Measure.count νF) :
      (ν.map q) Set.univ = μR Set.univ * νF Set.univ :=
    compactFactorCountCovolume Λ hinj μR μF (ν.map q) νF hq hνF
  rw [hΔ] at hmass
  simpa [Measure.map_apply q.continuous.measurable MeasurableSet.univ] using
    hmass Q.measure Q.compatible

section RegularElliptic

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [IsScalarTower E K A] [Algebra ℚ A] [IsScalarTower ℚ E A]
  [Module.Finite ℚ A] {n : ℕ} (D : CentralSimpleUnitaryData E K A n)
  {Φ : (E →+* ℝ) → (K →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "τ" γ:max => (σ).similitudeCentralizerInvolution γ
local notation "γr" γ:max => (σ).diagonalPoints ℝ γ

/-- Specialization to the centralizer of a rational point with regular elliptic
real image. -/
theorem regularEllipticSliceCovolumeFactorization (γ : (σ).similitudes)
    (hγ : KottwitzReal.IsRegularSemisimple D C (γr γ)) (he : KottwitzReal.IsElliptic D C (γr γ))
    (μR : Measure (τ γ).realSlice) (μF : Measure (τ γ).FiniteAdelicPoints)
    [IsFiniteMeasureOnCompacts μR] [IsFiniteMeasureOnCompacts μF]
    (ν : Measure (LeftQuotient (τ γ).rationalSliceSubgroup))
    (Q : FiniteCentralizerQuotient (τ γ) μF)
    (hν : IsCompatible (τ γ).rationalSliceSubgroup
      (sliceProductMeasure (τ γ) μR μF) Measure.count ν) :
    ν Set.univ = μR Set.univ * Q.measure Set.univ := by
  let : IsSimpleRing A := D.simple
  let : CompactSpace (sliceCentralizer D (γr γ)) :=
    isCompact_iff_compactSpace.mp (isCompact_sliceCentralizer_of_isRegularElliptic D C hγ he)
  let : CompactSpace (τ γ).realSlice :=
    (centralizerSliceEquiv σ γ).toHomeomorph.symm.compactSpace
  exact sliceCovolumeFactorization (τ γ) μR μF ν Q hν

end RegularElliptic

end Langlands.Shimura.KottwitzGlobal
