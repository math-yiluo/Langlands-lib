import Langlands.Shimura.PEL.HarrisKottwitzOrbitalCompatibility
import Langlands.Shimura.PEL.HarrisKottwitzProductTraceMeasure
import Langlands.Shimura.PEL.HarrisKottwitzOrbitalConjugacy
import Langlands.TraceFormula.TwistedOrbitalProduct
import Langlands.Analysis.Local.ProductHaarNormalization
import Langlands.Analysis.Local.WeightedOrbitalSubgroupDescent

/-! # Factorization of rational orbital integrals in Harris quotient coordinates -/

noncomputable section

open MeasureTheory
open Langlands.BaseChange Langlands.QuotientIntegration Langlands.TraceFormula
open Langlands.Shimura.KottwitzReal

set_option autoImplicit false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

variable {A : Type} [Ring A] [Algebra ℚ A] [Module.Finite ℚ A]
  (σ : AlgebraInvolution ℚ A)

local notation "G₁" => normOne σ
local notation "Gf" => AlgebraInvolution.FiniteAdelicPoints σ
local notation "H" => QuotientPoints σ

private local instance : MeasurableSpace Gf := borel _
private local instance : BorelSpace Gf := ⟨rfl⟩

private abbrev productChart : G₁ × Gf ≃ₜ* H := ContinuousMulEquiv.refl _

variable (γ : σ.similitudes)

local notation "ι" => productChart σ
local notation "δ" => rationalPoint σ γ
local notation "γ₁" => Prod.fst (ContinuousMulEquiv.symm ι δ)
local notation "γf" => Prod.snd (ContinuousMulEquiv.symm ι δ)
local notation "C₁" => twistedCentralizer (MonoidHom.id G₁) γ₁
local notation "Cf" => twistedCentralizer (MonoidHom.id Gf) γf
local notation "C" => centralizer σ γ
local notation "Γ" => rationalSubgroup σ
local notation "R" => rationalCentralizer σ γ

omit [Module.Finite ℚ A] in
private theorem productChart_id (p : G₁ × Gf) :
    MonoidHom.id H (ι p) = ι (MonoidHom.id G₁ p.1, MonoidHom.id Gf p.2) :=
  rfl

private abbrev subgroupMeasurableSpace (S : Subgroup G₁) : MeasurableSpace S :=
  Subtype.instMeasurableSpace

private theorem exists_realSubgroupMeasure_subtype (S : Subgroup G₁) (m₁ : Measure G₁)
    (ν₁ : Measure (LeftQuotient S)) {m : MeasurableSpace S}
    (hm : @BorelSpace S _ m) (η : @Measure S m)
    (hr : @Measure.IsMulRightInvariant S m _ η)
    (hfin : @IsFiniteMeasureOnCompacts S m _ η)
    (hpos : @Measure.IsOpenPosMeasure S _ m η)
    (hc : letI : MeasurableSpace S := m
      letI : BorelSpace S := hm
      letI := hr
      IsCompatible S m₁ η ν₁) :
    letI : MeasurableSpace S := subgroupMeasurableSpace σ S
    ∃ (η' : Measure S) (_ : η'.IsMulRightInvariant),
      IsFiniteMeasureOnCompacts η' ∧ η'.IsOpenPosMeasure ∧
      IsCompatible S m₁ η' ν₁ ∧ ∀ U : Set S, η' U = η U := by
  have h : m = subgroupMeasurableSpace σ S :=
    hm.measurable_eq.trans (Subtype.borelSpace (· ∈ S)).measurable_eq.symm
  subst m
  exact ⟨η, hr, hfin, hpos, hc, fun _ => rfl⟩

set_option maxHeartbeats 1300000 in
/-- Compatible quotient measures at the real and finite factors give an
orbital quotient measure for the product Haar measure on the Harris quotient. -/
theorem exists_productOrbitalMeasures [SecondCountableTopology Gf]
    (m₁ : Measure G₁) (mf : Measure Gf)
    [IsFiniteMeasureOnCompacts m₁] [IsFiniteMeasureOnCompacts mf]
    (μ₁ : Measure C₁) (μf : Measure Cf)
    [IsFiniteMeasureOnCompacts μ₁] [IsFiniteMeasureOnCompacts μf]
    [μ₁.IsMulRightInvariant] [μf.IsMulRightInvariant]
    [μ₁.IsOpenPosMeasure] [μf.IsOpenPosMeasure]
    (ν₁ : Measure (LeftQuotient C₁)) (νf : Measure (LeftQuotient Cf))
    (h₁ : IsCompatible C₁ m₁ μ₁ ν₁) (hf : IsCompatible Cf mf μf νf) :
    let η := realFiniteCentralizerMeasure (σ := σ) γ μ₁ μf
    ∃ (ν : Measure (LeftQuotient C)) (_ : η.IsMulRightInvariant),
      IsFiniteMeasureOnCompacts η ∧ η.IsOpenPosMeasure ∧
      IsCompatible C (Measure.map (fun x : G₁ × Gf => (x : H)) (m₁.prod mf)) η ν ∧
      ∀ (f : σ.Points ℝ → ℂ) (φ : Gf → ℂ),
        orbitalIntegral (rationalPoint σ γ) ν (orbitTest σ f φ γ) =
          orbitalIntegral γ₁ ν₁ (fun x => f (scalarPoint σ
            (scale σ (σ.diagonalPoints ℝ γ)) * x.val)) * orbitalIntegral γf νf φ := by
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  have hc₁ : IsClosed (C₁ : Set G₁) := isClosed_twistedCentralizer_id γ₁
  have hcf : IsClosed (Cf : Set Gf) := isClosed_twistedCentralizer_id γf
  let : LocallyCompactSpace C₁ := hc₁.locallyCompactSpace
  let : LocallyCompactSpace Cf := hcf.locallyCompactSpace
  let : SecondCountableTopology C₁ := TopologicalSpace.Subtype.secondCountableTopology (C₁ : Set G₁)
  let : SecondCountableTopology Cf := TopologicalSpace.Subtype.secondCountableTopology (Cf : Set Gf)
  let : SigmaFinite μ₁ := sigmaFinite_of_locallyFinite
  let : SigmaFinite μf := sigmaFinite_of_locallyFinite
  let η := realFiniteCentralizerMeasure (σ := σ) γ μ₁ μf
  let hθ := productChart_id σ
  let ν := twistedOrbitProductMeasure (G := H) ι (MonoidHom.id G₁) (MonoidHom.id Gf)
    (MonoidHom.id H) hθ δ ν₁ νf
  have h := twistedOrbitalProduct (G := H) ι (MonoidHom.id G₁) (MonoidHom.id Gf) (MonoidHom.id H)
    hθ δ m₁ mf μ₁ μf ν₁ νf
  obtain ⟨hc, ho⟩ := h hc₁ hcf h₁ hf
  have hr : η.IsMulRightInvariant := twistedCentralizerProductMeasure_rightInvariant (G := H)
    ι (MonoidHom.id G₁) (MonoidHom.id Gf) (MonoidHom.id H) hθ δ μ₁ μf
  have hfin : IsFiniteMeasureOnCompacts η := twistedCentralizerProductMeasure_finiteOnCompacts (G := H)
    ι (MonoidHom.id G₁) (MonoidHom.id Gf) (MonoidHom.id H) hθ δ μ₁ μf
  have hpos : η.IsOpenPosMeasure := twistedCentralizerProductMeasure_openPos (G := H)
    ι (MonoidHom.id G₁) (MonoidHom.id Gf) (MonoidHom.id H) hθ δ μ₁ μf
  refine ⟨ν, hr, hfin, hpos, hc, ?_⟩
  intro f φ
  exact ho (fun x => f (scalarPoint σ (scale σ (σ.diagonalPoints ℝ γ)) * x.val)) φ

set_option maxHeartbeats 1300000 in
/-- The geometric term for arbitrary compatible measures equals the rational
covolume for the product centralizer measure times the two local integrals. -/
theorem exists_rationalCovolume_mul_orbitalIntegral_product
    [SecondCountableTopology Gf] [DiscreteTopology Γ]
    (m₁ : Measure G₁) (mf : Measure Gf)
    [IsFiniteMeasureOnCompacts m₁] [IsFiniteMeasureOnCompacts mf]
    (μ₁ : Measure C₁) (μf : Measure Cf)
    [hfin₁ : IsFiniteMeasureOnCompacts μ₁] [hfinf : IsFiniteMeasureOnCompacts μf]
    [hr₁ : μ₁.IsMulRightInvariant] [hrf : μf.IsMulRightInvariant]
    [hpos₁ : μ₁.IsOpenPosMeasure] [hposf : μf.IsOpenPosMeasure]
    (ν₁ : Measure (LeftQuotient C₁)) (νf : Measure (LeftQuotient Cf))
    (h₁ : IsCompatible C₁ m₁ μ₁ ν₁) (hf : IsCompatible Cf mf μf νf)
    (d : TwistedGeometricMeasures Γ (MonoidHom.id H) δ
      (Measure.map (fun x : G₁ × Gf => (x : H)) (m₁.prod mf))) :
    ∃ νr : Measure (LeftQuotient R),
      IsCompatible R (realFiniteCentralizerMeasure (σ := σ) γ μ₁ μf) Measure.count νr ∧
      ∀ (f : σ.Points ℝ → ℂ) (φ : Gf → ℂ),
        d.term (orbitTest σ f φ γ) =
          ((νr Set.univ).toReal : ℂ) *
            (orbitalIntegral γ₁ ν₁ (fun x => f (scalarPoint σ
              (scale σ (σ.diagonalPoints ℝ γ)) * x.val)) * orbitalIntegral γf νf φ) := by
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : T2Space H := inferInstanceAs (T2Space (G₁ × Gf))
  let : LocallyCompactSpace H := inferInstanceAs (LocallyCompactSpace (G₁ × Gf))
  let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (G₁ × Gf))
  obtain ⟨ν, hr, hfin, hpos, hc, ho⟩ :=
    exists_productOrbitalMeasures σ γ m₁ mf μ₁ μf ν₁ νf h₁ hf
  let η : Measure C := realFiniteCentralizerMeasure (σ := σ) γ μ₁ μf
  let : η.IsMulRightInvariant := hr
  let : IsFiniteMeasureOnCompacts η := hfin
  let : η.IsOpenPosMeasure := hpos
  let : d.centralizer.IsMulRightInvariant := d.rightInvariant
  let : IsFiniteMeasureOnCompacts d.centralizer := d.finiteOnCompacts
  let : d.centralizer.IsOpenPosMeasure := d.openPos
  have hclosed : IsClosed (C : Set H) := isClosed_twistedCentralizer_id δ
  let : LocallyCompactSpace C := hclosed.locallyCompactSpace
  let : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set H)
  obtain ⟨a, ha, haη⟩ := exists_eq_smul_of_isMulRightInvariant d.centralizer η
  let νr := a • d.rational
  have hνr : IsCompatible R η Measure.count νr := by
    rw [haη]
    exact d.rational_compatible.smul_ambient ha
  have hterm := (twistedOrbitalTerm_eq_of_isCompatible (G := H) Γ (MonoidHom.id H)
    continuous_id δ _ d.centralizer η d.orbital_compatible hc d.rational_compatible hνr).2.2
  refine ⟨νr, hνr, fun f φ => ?_⟩
  exact (hterm (orbitTest σ f φ γ)).trans
    (congrArg (fun z : ℂ => ((νr Set.univ).toReal : ℂ) * z) (ho f φ))

set_option maxHeartbeats 1400000 in
/-- Compactness of the rational quotient supplies compatible finite orbital
measures at the finite component of a rational point. -/
theorem exists_finiteOrbitalMeasures_of_compact
    [SecondCountableTopology Gf] [DiscreteTopology Γ] [CompactSpace (LeftQuotient Γ)]
    (mf : Measure Gf) [mf.IsHaarMeasure] [mf.IsMulRightInvariant] :
    ∃ (μf : Measure Cf) (_ : μf.IsMulRightInvariant) (_ : μf.IsHaarMeasure)
      (νf : Measure (LeftQuotient Cf)), IsCompatible Cf mf μf νf := by
  let : T2Space G₁ := t2Space_normOne σ
  let : LocallyCompactSpace G₁ := locallyCompactSpace_normOne σ
  let : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  let : T2Space H := inferInstanceAs (T2Space (G₁ × Gf))
  let : LocallyCompactSpace H := inferInstanceAs (LocallyCompactSpace (G₁ × Gf))
  let : SecondCountableTopology H := inferInstanceAs (SecondCountableTopology (G₁ × Gf))
  have hc : IsClosed (C : Set H) := isClosed_twistedCentralizer_id δ
  have hc₁ : IsClosed (C₁ : Set G₁) := isClosed_twistedCentralizer_id γ₁
  have hcf : IsClosed (Cf : Set Gf) := isClosed_twistedCentralizer_id γf
  let : LocallyCompactSpace C := hc.locallyCompactSpace
  let : LocallyCompactSpace C₁ := hc₁.locallyCompactSpace
  let : LocallyCompactSpace Cf := hcf.locallyCompactSpace
  let : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set H)
  let : SecondCountableTopology C₁ := TopologicalSpace.Subtype.secondCountableTopology (C₁ : Set G₁)
  let : SecondCountableTopology Cf := TopologicalSpace.Subtype.secondCountableTopology (Cf : Set Gf)
  let : PolishSpace C := polishSpace_of_locallyCompact_group C
  let : DiscreteTopology R := discreteTopology_subgroupOf Γ C
  let r : Γ := ⟨δ, ⟨γ, rfl⟩⟩
  have hcompact : CompactSpace (LeftQuotient R) :=
    compactSpace_rationalCentralizer_of_compact Γ r
  let μ : Measure C := Measure.haar
  let : μ.IsMulRightInvariant := Langlands.Global.compactDiscreteQuotientHaarRightInvariant
    C R (SetLike.isDiscrete_iff_discreteTopology.mpr inferInstance) hcompact
  let e : C₁ × Cf ≃ₜ* C := (prodSubgroupHomeomorph C₁ Cf).symm.trans
    (twistedCentralizerProductEquiv ι (MonoidHom.id G₁) (MonoidHom.id Gf)
      (MonoidHom.id H) (productChart_id σ) δ)
  obtain ⟨μf, hh, hreg, hr, _⟩ :=
    productHaarNormalization e (Measure.haar : Measure C₁) μ
      inferInstance inferInstance inferInstance
  let : μf.IsHaarMeasure := hh
  let : μf.Regular := hreg
  let : μf.IsMulRightInvariant := hr
  obtain ⟨νf, hνf⟩ := compatibleMeasureExists Cf hcf mf μf
  exact ⟨μf, hr, hh, νf, hνf⟩

variable {σ} in
/-- The measures of an ordinary rational trace summand in the framework for
the identity twist. -/
def GeometricSide.termMeasures {m : Measure H} {f : σ.Points ℝ → ℂ}
    {φ : Gf → ℂ} (S : GeometricSide σ m f φ) (i : Fin S.count) :
    TwistedGeometricMeasures Γ (MonoidHom.id H) (rationalPoint σ (S.rep i)) m where
  centralizer := S.centralizerMeasure i
  rightInvariant := S.rightInvariant i
  finiteOnCompacts := S.finiteOnCompacts i
  openPos := S.openPos i
  orbital := S.quotientMeasure i
  rational := S.rationalQuotientMeasure i
  orbital_compatible := S.compatible i
  rational_compatible := S.rationalCompatible i

section RealOrbitalMeasures

open NumberField

set_option quotPrecheck false

variable {E F B : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [_root_.Algebra.IsQuadraticExtension E F]
  [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower E F B]
  [Algebra ℚ B] [IsScalarTower ℚ E B] [Module.Finite ℚ B]
  {n : ℕ} (D : CentralSimpleUnitaryData E F B n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (charts : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "s" => D.rationalInvolution
local notation "Greal" => normOne s

set_option maxHeartbeats 500000 in
/-- The real factor in the rational product formula can use the prescribed
trace-density normalization and the associated real quotient measure. -/
theorem exists_realFactorMeasure_of_orbitalMeasures (m₁ : Measure Greal)
    (x : AlgebraInvolution.Points s ℝ) {c : ℝ}
    (M : OrbitalMeasures D charts m₁ x c) :
    let Creal := sliceCentralizer D x
    letI : MeasurableSpace Creal := Subtype.instMeasurableSpace
    ∃ (μ₁ : Measure Creal) (_ : μ₁.IsMulRightInvariant),
      IsFiniteMeasureOnCompacts μ₁ ∧ μ₁.IsOpenPosMeasure ∧
      IsCompatible Creal m₁ μ₁ M.quotient ∧ ∀ U : Set Creal, μ₁ U = M.centralizer U := by
  exact exists_realSubgroupMeasure_subtype s (sliceCentralizer D x) m₁ M.quotient
    (sliceCentralizerBorelSpace D x)
    M.centralizer M.rightInvariant M.haar.toIsFiniteMeasureOnCompacts
    M.haar.toIsOpenPosMeasure M.compatible

local notation "Gfinite" => AlgebraInvolution.FiniteAdelicPoints s
local notation "Gquot" => QuotientPoints s
local notation "realPoint" γ:max => D.rationalInvolution.diagonalPoints ℝ γ
local notation "finitePoint" γ:max => D.rationalInvolution.finiteAdelicDiagonal γ
local notation "Cfinite" γ:max => twistedCentralizer (MonoidHom.id Gfinite) (finitePoint γ)

set_option maxHeartbeats 1400000 in
/-- The real factor in a rational geometric term can be evaluated at any
conjugate real representative with the same positive trace density. -/
theorem exists_rationalCovolume_mul_orbitalIntegral_of_isConj
    [SecondCountableTopology Gfinite] [DiscreteTopology (rationalSubgroup s)]
    (γ : AlgebraInvolution.similitudes s) (m₁ : Measure Greal) [m₁.IsHaarMeasure]
    (mf : Measure Gfinite) [IsFiniteMeasureOnCompacts mf]
    {x : AlgebraInvolution.Points s ℝ} (hx : IsSemisimple D charts x)
    (hconj : IsConj x (realPoint γ)) {c : ℝ} (hc : 0 < c)
    (O : OrbitalMeasures D charts m₁ x c)
    (O' : OrbitalMeasures D charts m₁ (realPoint γ) c)
    (μf : Measure (Cfinite γ)) [hfinf : IsFiniteMeasureOnCompacts μf]
    [hrf : μf.IsMulRightInvariant] [hposf : μf.IsOpenPosMeasure]
    (νf : Measure (LeftQuotient (Cfinite γ))) (hf : IsCompatible (Cfinite γ) mf μf νf)
    (d : TwistedGeometricMeasures (rationalSubgroup s) (MonoidHom.id Gquot) (rationalPoint s γ)
      (Measure.map (fun x : Greal × Gfinite => (x : Gquot)) (m₁.prod mf))) :
    letI : MeasurableSpace (sliceCentralizer D (realPoint γ)) := Subtype.instMeasurableSpace
    ∃ (μ₁ : Measure (sliceCentralizer D (realPoint γ)))
      (_ : μ₁.IsMulRightInvariant),
      (∀ U, μ₁ U = O'.centralizer U) ∧
      ∃ νr : Measure (LeftQuotient (rationalCentralizer s γ)),
        IsCompatible (rationalCentralizer s γ) (realFiniteCentralizerMeasure (σ := s) γ μ₁ μf)
          Measure.count νr ∧
        ∀ (f : AlgebraInvolution.Points s ℝ → ℂ) (φ : Gfinite → ℂ),
          d.term (orbitTest s f φ γ) =
            (((νr Set.univ).toReal : ℂ) * orbitalIntegral (finitePoint γ) νf φ) *
              orbitalIntegral (normalized s x) O.quotient (KottwitzReal.orbitalTest D x f) := by
  let : MeasurableSpace (sliceCentralizer D (realPoint γ)) := Subtype.instMeasurableSpace
  obtain ⟨μ₁, hr, hfin, hpos, hμ₁, hmass⟩ :=
    exists_realFactorMeasure_of_orbitalMeasures D charts m₁ (realPoint γ) O'
  obtain ⟨νr, hνr, hterm⟩ :=
    exists_rationalCovolume_mul_orbitalIntegral_product s γ m₁ mf μ₁ μf
      (hfin₁ := hfin) (hfinf := hfinf) (hr₁ := hr) (hrf := hrf) (hpos₁ := hpos) (hposf := hposf)
      O'.quotient νf hμ₁ hf d
  refine ⟨μ₁, hr, hmass, νr, hνr, fun f φ => ?_⟩
  have hreal := (orbitalValues_conj D charts hx hconj hc rfl O O' f).2
  calc
    _ = ((νr Set.univ).toReal : ℂ) *
        (orbitalIntegral (normalized s (realPoint γ)) O'.quotient
          (KottwitzReal.orbitalTest D (realPoint γ) f) *
            orbitalIntegral (finitePoint γ) νf φ) := hterm f φ
    _ = _ := by
      rw [← hreal]
      ac_rfl

end RealOrbitalMeasures

end Langlands.Shimura.KottwitzGlobal
