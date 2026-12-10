import Langlands.BaseChange.ConcordantScalarTranslate
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerProductMeasure
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzFiniteCovolumeTransport
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparison

/-! # Transport of the three centralizer factors at a rational lift -/

noncomputable section

open NumberField MeasureTheory MeasureTheory.Measure
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzLocal Langlands.Shimura.KottwitzReal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.PEL.KottwitzPointCount
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance] finiteAdelicMeasurableSpace finiteAdelicBorelSpace
  localPointsMeasurableSpace localPointsBorelSpace primeToPointsMeasurableSpace primeToPointsBorelSpace

private abbrev ordinaryCentralizer {G : Type} [Group G] (x : G) :=
  twistedCentralizer (MonoidHom.id G) x

section Finite

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  {σ : AlgebraInvolution ℚ A} (p : ℕ) [Fact p.Prime] (γ : σ.similitudes)

local notation "Af" => FiniteAdeles ℚ
local notation "Fp" => BaseField p
local notation "Aaway" => PrimeToFiniteAdeles p
local notation "τ" => σ.similitudeCentralizerInvolution γ
local notation "γf" => σ.finiteAdelicDiagonal γ
local notation "Cf" => ordinaryCentralizer γf
local notation "γp" => (localSplit p σ γf).1
local notation "γaway" => (localSplit p σ γf).2
local notation "Cp" => ordinaryCentralizer γp
local notation "Caway" => ordinaryCentralizer γaway

private theorem split_diagonal :
    localSplit p σ γf = (σ.diagonalPoints Fp γ, σ.diagonalPoints Aaway γ) := by
  apply Prod.ext
  · rw [localSplit_apply_fst, finiteLocalMap_diagonal]
  · simp only [localSplit_apply, finiteAdelicPointsSplit_apply_snd]
    exact σ.pointsMap_diagonalPoints _ γ

/-- The \(p\)-component of the rational centralizer, viewed as the centralizer
of the projected finite diagonal. -/
def centralizerAtPContinuousEquiv : (τ).Points Fp ≃ₜ* Cp :=
  (σ.similitudeCentralizerPointsContinuousEquiv γ Fp).trans
    (subgroupContinuousMulEquivOfEq
      (congrArg ordinaryCentralizer (congrArg Prod.fst (split_diagonal p γ)).symm))

/-- The prime-to-\(p\) component of the rational centralizer, viewed as the
centralizer of the projected finite diagonal. -/
def centralizerAwayContinuousEquiv : (τ).PrimeToPoints p ≃ₜ* Caway :=
  (σ.similitudeCentralizerPointsContinuousEquiv γ Aaway).trans
    (subgroupContinuousMulEquivOfEq
      (congrArg ordinaryCentralizer (congrArg Prod.snd (split_diagonal p γ)).symm))

omit [Module.Finite ℚ A] in
private theorem centralizerPoints_map
    {S T : Type} [CommRing S] [Algebra ℚ S] [TopologicalSpace S] [IsTopologicalRing S]
    [CommRing T] [Algebra ℚ T] [TopologicalSpace T] [IsTopologicalRing T]
    (f : S →ₐ[ℚ] T) (x : (τ).Points S) :
    σ.pointsMap f (σ.similitudeCentralizerPointsContinuousEquiv γ S x).val =
      (σ.similitudeCentralizerPointsContinuousEquiv γ T ((τ).pointsMap f x)).val := by
  apply Subtype.ext
  apply Prod.ext
  · apply Units.ext
    change changeCoefficients f (σ.similitudeCentralizerInclusion γ S (x.val.1 : S ⊗[ℚ] _)) =
      σ.similitudeCentralizerInclusion γ T (changeCoefficients f (x.val.1 : S ⊗[ℚ] _))
    generalize (x.val.1 : S ⊗[ℚ] σ.similitudeCentralizerAlgebra γ) = z
    induction z using TensorProduct.inductionOn with
    | tmul s b => rfl
    | add z₁ z₂ h₁ h₂ => simp only [map_add, h₁, h₂]
  · rfl

private theorem centralizerPoints_split (x : (τ).FiniteAdelicPoints) :
    localSplit p σ (σ.similitudeCentralizerPointsContinuousEquiv γ Af x).val =
      ((centralizerAtPContinuousEquiv p γ (localSplit p (τ) x).1).val,
        (centralizerAwayContinuousEquiv p γ (localSplit p (τ) x).2).val) := by
  apply Prod.ext
  · simp only [centralizerAtPContinuousEquiv, localSplit_apply_fst]
    exact centralizerPoints_map γ (finiteEvaluation (rationalPrimePlace p)) x
  · simp only [centralizerAwayContinuousEquiv, localSplit_apply, finiteAdelicPointsSplit_apply_snd]
    exact centralizerPoints_map γ (primeToFiniteRestriction p).toAlgHom x

/-- The finite centralizer identification maps the split measure on the
centralizer algebra to the product of the two identified measures. -/
abbrev SplitFiniteCentralizerNormalizationStatement : Prop :=
  ∀ (μp : Measure ((τ).Points Fp)) (μaway : Measure ((τ).PrimeToPoints p)) [SFinite μaway],
    (splitFiniteAmbientMeasure p μp μaway).map
        (σ.similitudeCentralizerPointsContinuousEquiv γ Af) =
      splitFiniteCentralizerMeasure p γf
        (μp.map (centralizerAtPContinuousEquiv p γ))
        (μaway.map (centralizerAwayContinuousEquiv p γ))

set_option maxHeartbeats 1000000 in
theorem splitFiniteCentralizerNormalization : SplitFiniteCentralizerNormalizationStatement p γ := by
  intro μp μaway _
  let e := localSplit p (τ)
  let s := localSplit p σ
  let f := σ.similitudeCentralizerPointsContinuousEquiv γ Af
  let r := centralizerAtPContinuousEquiv p γ
  let a := centralizerAwayContinuousEquiv p γ
  let j := (prodSubgroupHomeomorph Cp Caway).symm.trans
    (twistedCentralizerProductEquiv s.symm (MonoidHom.id _) (MonoidHom.id _)
      (MonoidHom.id _) (fun _ => rfl) γf)
  let : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology σ.FiniteAdelicPoints := points_secondCountableTopology σ Af
  let : SecondCountableTopology (τ).FiniteAdelicPoints := points_secondCountableTopology (τ) Af
  let : SecondCountableTopology (σ.Points Fp) :=
    (s.symm.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkLeft (1 : σ.PrimeToPoints p))).secondCountableTopology
  let : SecondCountableTopology (σ.PrimeToPoints p) :=
    (s.symm.toHomeomorph.isEmbedding.comp (isEmbedding_prodMkRight (1 : σ.Points Fp))).secondCountableTopology
  let : SecondCountableTopology ((τ).Points Fp) :=
    (e.symm.toHomeomorph.isEmbedding.comp
      (isEmbedding_prodMkLeft (1 : (τ).PrimeToPoints p))).secondCountableTopology
  let : SecondCountableTopology ((τ).PrimeToPoints p) :=
    (e.symm.toHomeomorph.isEmbedding.comp
      (isEmbedding_prodMkRight (1 : (τ).Points Fp))).secondCountableTopology
  let : SecondCountableTopology Cp :=
    TopologicalSpace.Subtype.secondCountableTopology (Cp : Set (σ.Points Fp))
  let : SecondCountableTopology Caway :=
    TopologicalSpace.Subtype.secondCountableTopology (Caway : Set (σ.PrimeToPoints p))
  have hr : Measurable r := r.continuous.measurable
  have ha : Measurable a := a.continuous.measurable
  have hf : Measurable f := f.continuous.measurable
  have he : Measurable e.symm := e.symm.continuous.measurable
  have hj : Measurable j := j.continuous.measurable
  have hmap : ((μp.map r).prod (μaway.map a)).map j =
      splitFiniteCentralizerMeasure p γf (μp.map r) (μaway.map a) := by
    symm
    exact Measure.map_map
      ((twistedCentralizerProductEquiv s.symm (MonoidHom.id _) (MonoidHom.id _)
        (MonoidHom.id _) (fun _ => rfl) γf).continuous.measurable)
      ((prodSubgroupHomeomorph Cp Caway).symm.continuous.measurable)
  change ((μp.prod μaway).map e.symm).map f =
    splitFiniteCentralizerMeasure p γf (μp.map r) (μaway.map a)
  rw [← hmap, Measure.map_map hf he, Measure.map_prod_map _ _ hr ha,
    Measure.map_map hj (hr.prodMap ha)]
  congr 1
  funext x
  apply Subtype.ext
  apply s.injective
  change s (f (e.symm x)).val = s (s.symm ((r x.1).val, (a x.2).val))
  rw [s.apply_symm_apply, centralizerPoints_split]
  change ((r (e (e.symm x)).1).val, (a (e (e.symm x)).2).val) = _
  rw [e.apply_symm_apply]

end Finite

section Rational

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A]
  [Algebra E A] [Algebra ℚ A] [IsScalarTower ℚ E A] [Module.Finite ℚ A] {n : ℕ}
  {D : CentralSimpleUnitaryData E K A n} {γ η : D.rationalInvolution.similitudes}
  (e : RegularCentralizerTransport D γ η) (p : ℕ) [Fact p.Prime]

local notation "σ" => D.rationalInvolution
local notation "τ" x:max => (σ).similitudeCentralizerInvolution x
local notation "Af" => FiniteAdeles ℚ
local notation "Fp" => BaseField p
local notation "Aaway" => PrimeToFiniteAdeles p
local notation "Cf" => ordinaryCentralizer ((σ).finiteAdelicDiagonal η)

/-- The real slice factor of the rational centralizer transport. -/
def RegularCentralizerTransport.realSliceEquiv : (τ γ).realSlice ≃ₜ* (τ η).realSlice :=
  let a := (σ).similitudeCentralizerConj γ η e.conjugator e.conjugates
  similitudeRealSliceEquiv (τ γ) (τ η)
    (Algebra.TensorProduct.congr (AlgEquiv.refl : ℝ ≃ₐ[ℝ] ℝ) a)
    (baseChange_congr_involution (τ γ) (τ η) a e.intertwines ℝ)

attribute [-instance] sliceCentralizerMeasurableSpace sliceCentralizerBorelSpace in
/-- Transport from the reference adelic slice to the centralizer at the
lift is the transported product of the real, local and away measures. -/
abbrev RegularGeometricCentralizerNormalizationStatement : Prop :=
  ∀ (μ₁ : Measure (τ γ).realSlice) (μp : Measure ((τ γ).Points Fp))
    (μaway : Measure ((τ γ).PrimeToPoints p)) [SFinite μp] [SFinite μaway],
    (sliceProductMeasure (τ γ) μ₁ (splitFiniteAmbientMeasure p μp μaway)).map e.adelicEquiv =
      realFiniteCentralizerMeasure η
        (μ₁.map (e.realSliceEquiv.trans (centralizerSliceEquiv σ η)))
        (splitFiniteCentralizerMeasure p ((σ).finiteAdelicDiagonal η)
          (μp.map ((e.pointsContinuousEquiv Fp).trans (centralizerAtPContinuousEquiv p η)))
          (μaway.map ((e.pointsContinuousEquiv Aaway).trans (centralizerAwayContinuousEquiv p η))))

attribute [-instance] sliceCentralizerMeasurableSpace sliceCentralizerBorelSpace in
set_option maxHeartbeats 1800000 in
theorem regularGeometricCentralizerNormalization :
    RegularGeometricCentralizerNormalizationStatement e p := by
  intro μ₁ μp μaway _ _
  let a := (σ).similitudeCentralizerConj γ η e.conjugator e.conjugates
  let v := similitudeAdelicSliceEquiv (τ γ) (τ η) a e.intertwines
  let c := centralizerSliceProductEquiv σ η
  let r := centralizerSliceEquiv σ η
  let f : (τ η).FiniteAdelicPoints ≃ₜ* Cf := (σ).similitudeCentralizerPointsContinuousEquiv η Af
  let pEquiv := centralizerAtPContinuousEquiv p η
  let awayEquiv := centralizerAwayContinuousEquiv p η
  let μf := splitFiniteAmbientMeasure p μp μaway
  let m₁ := μ₁.map e.realSliceEquiv
  let mf := μf.map (e.pointsContinuousEquiv Af)
  let : SFinite μf :=
    inferInstanceAs (SFinite ((μp.prod μaway).map (localSplit p (τ γ)).symm))
  let : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology (σ).FiniteAdelicPoints := points_secondCountableTopology σ Af
  let : SecondCountableTopology (τ γ).FiniteAdelicPoints := points_secondCountableTopology (τ γ) Af
  let : SecondCountableTopology (τ η).FiniteAdelicPoints := points_secondCountableTopology (τ η) Af
  let : SecondCountableTopology (normOne σ) := secondCountableTopology_normOne σ
  have hv : Measurable v := v.continuous.measurable
  have hc : Measurable c := c.continuous.measurable
  have hci : Measurable c.symm := c.symm.continuous.measurable
  have hr : Measurable r := r.continuous.measurable
  have hri : Measurable r.symm := r.symm.continuous.measurable
  have hf : Measurable f := f.continuous.measurable
  have hfi : Measurable f.symm := f.symm.continuous.measurable
  have hprod : (sliceProductMeasure (τ γ) μ₁ μf).map v = sliceProductMeasure (τ η) m₁ mf :=
    sliceProductMeasure_map (τ γ) (τ η) μ₁ μf v e.realSliceEquiv (e.pointsContinuousEquiv Af) (fun _ => rfl)
  have hreal :
      (realFiniteCentralizerMeasure η (m₁.map r) (mf.map f)).map c.symm =
        sliceProductMeasure (τ η) m₁ mf := by
    have h₁ : (m₁.map r).map r.symm = m₁ := by
      rw [Measure.map_map hri hr, show r.symm ∘ r = id from funext r.symm_apply_apply, Measure.map_id]
    have h₂ : (mf.map f).map f.symm = mf := by
      rw [Measure.map_map hfi hf, show f.symm ∘ f = id from funext f.symm_apply_apply, Measure.map_id]
    exact (map_productCentralizerMeasure_sliceProductEquiv σ η (m₁.map r) (mf.map f)).trans
      (congrArg₂ (sliceProductMeasure (τ η)) h₁ h₂)
  have hinv := congrArg (Measure.map c) hreal
  change ((realFiniteCentralizerMeasure η (m₁.map r) (mf.map f)).map c.symm).map c =
    (sliceProductMeasure (τ η) m₁ mf).map c at hinv
  rw [Measure.map_map hc hci, show c ∘ c.symm = id from funext c.apply_symm_apply, Measure.map_id] at hinv
  have hfinite : mf.map f = splitFiniteCentralizerMeasure p ((σ).finiteAdelicDiagonal η)
      ((μp.map (e.pointsContinuousEquiv Fp)).map pEquiv)
      ((μaway.map (e.pointsContinuousEquiv Aaway)).map awayEquiv) := by
    have hs := splitFiniteCentralizerMeasureTransport (τ γ) (τ η) a e.intertwines p μp μaway
    change mf = splitFiniteAmbientMeasure p (μp.map (e.pointsContinuousEquiv Fp))
      (μaway.map (e.pointsContinuousEquiv Aaway)) at hs
    rw [hs]
    exact splitFiniteCentralizerNormalization p η _ _
  calc
    _ = ((sliceProductMeasure (τ γ) μ₁ μf).map v).map c := (Measure.map_map hc hv).symm
    _ = (sliceProductMeasure (τ η) m₁ mf).map c := congrArg (Measure.map c) hprod
    _ = realFiniteCentralizerMeasure η (m₁.map r) (mf.map f) := hinv.symm
    _ = _ := congrArg₂ (realFiniteCentralizerMeasure η)
      (Measure.map_map hr e.realSliceEquiv.continuous.measurable)
      (hfinite.trans (congrArg₂ (splitFiniteCentralizerMeasure p ((σ).finiteAdelicDiagonal η))
        (Measure.map_map pEquiv.continuous.measurable (e.pointsContinuousEquiv Fp).continuous.measurable)
        (Measure.map_map awayEquiv.continuous.measurable
          (e.pointsContinuousEquiv Aaway).continuous.measurable)))

end Rational

end Langlands.Shimura.KottwitzGlobal
