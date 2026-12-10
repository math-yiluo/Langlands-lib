import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzCovolumeFactorization
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzFiniteCovolumeTransport
import Langlands.Shimura.PEL.RightFrame.HarrisTaylorCMKottwitzRegularCountTestComparison

/-! # The finite covolume of a regular triple -/

noncomputable section

open NumberField MeasureTheory Topology
open Langlands.BaseChange Langlands.Global Langlands.QuotientIntegration
open Langlands.Shimura.AlgebraInvolution Langlands.Shimura.KottwitzLocal
open Langlands.Shimura.KottwitzUnramified Langlands.Shimura.PEL.KottwitzPointCount

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzGlobal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace finiteAdelicMeasurableSpace
  finiteAdelicBorelSpace localPointsMeasurableSpace localPointsBorelSpace
  primeToPointsMeasurableSpace primeToPointsBorelSpace

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A]
  [Algebra E A] [Algebra K A] [Algebra ℚ A]
  [IsScalarTower ℚ E A] [IsScalarTower ℚ K A] [Module.Finite ℚ A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  {c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n}
  {θ : ℂ →+* PadicAlgCl p} {nfun : (K →+* ℂ) → ℕ} {j : ℕ}
  {T : TestDatum.{0, 0, 0, 0} c θ nfun j}

private local instance (F : PadicField.{0} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

variable {a : RegularRationalStableClass D} (M : RegularStableCentralizerMeasures D a p)
  {t : KottwitzTriple D p T.extension.field.Carrier}
  {μaway : Measure (D.rationalInvolution.PrimeToPoints p)}
  {μp : letI := T.extension.localData.topology
    Measure T.ExtensionPoints}
  (I : RegularTripleOrbitalData T t μaway μp)

/-- For the reference torus with compact real slice, its adelic counting
covolume is the real reference mass times the finite counting covolume of
a triple whose centralizer Haar factors are obtained by transport. -/
abbrev RegularTripleCovolumeStatement : Prop :=
  ∀ [CompactSpace (D.rationalInvolution.similitudeCentralizerInvolution M.reference).realSlice],
    FiniteCentralizerQuotient
      (D.rationalInvolution.similitudeCentralizerInvolution M.reference) M.finite.product →
    ∀ e : RegularCentralizerTransport D M.reference t.rational,
      M.finite.atP.map (e.pointsContinuousEquiv (BaseField p)) = I.finite.atP →
      M.finite.away.map (e.pointsContinuousEquiv (PrimeToFiniteAdeles p)) = I.finite.away →
      M.rational Set.univ = M.real Set.univ * I.finiteQuotient.measure Set.univ

theorem regularTripleCovolume : RegularTripleCovolumeStatement M I := by
  intro _ Q e hp haway
  let : IsSimpleRing A := D.simple
  let s := D.rationalInvolution.similitudeCentralizerInvolution M.reference
  let s' := D.rationalInvolution.similitudeCentralizerInvolution t.rational
  let b := D.rationalInvolution.similitudeCentralizerConj
    M.reference t.rational e.conjugator e.conjugates
  let f := e.pointsContinuousEquiv (PrimeToFiniteAdeles p)
  have hf : Measurable (f : s.PrimeToPoints p → s'.PrimeToPoints p) :=
    f.continuous.measurable
  have hfs : Measurable (f.symm : s'.PrimeToPoints p → s.PrimeToPoints p) :=
    f.symm.continuous.measurable
  have hpull : I.finite.away.map f.symm = M.finite.away := by
    rw [← haway, Measure.map_map hfs hf,
      show (f.symm : _ → _) ∘ f = id from funext f.symm_apply_apply, Measure.map_id]
  let : I.finite.away.IsHaarMeasure := by
    rw [I.finite_away]
    let := I.away.haar ⟨t.away, Set.mem_singleton _⟩
    exact I.awayEquiv.symm.isHaarMeasure_map _
  let : M.finite.away.IsHaarMeasure := hpull ▸ f.symm.isHaarMeasure_map I.finite.away
  let k := localSplit p s
  let : SecondCountableTopology (FiniteAdeles ℚ) := finiteAdeles_secondCountableTopology ℚ
  let : SecondCountableTopology s.FiniteAdelicPoints :=
    points_secondCountableTopology s (FiniteAdeles ℚ)
  let : SecondCountableTopology (s.PrimeToPoints p) :=
    (k.symm.toHomeomorph.isEmbedding.comp
      (isEmbedding_prodMkRight (1 : s.Points (BaseField p)))).secondCountableTopology
  let : LocallyCompactSpace (s.Points (BaseField p) × s.PrimeToPoints p) :=
    k.toHomeomorph.locallyCompactSpace_iff.mp inferInstance
  let : LocallyCompactSpace (s.PrimeToPoints p) :=
    (isOpenQuotientMap_snd (X := s.Points (BaseField p))).locallyCompactSpace
  let : M.finite.product.IsHaarMeasure := M.finite.haar
  have hproduct := splitFiniteCentralizerMeasureTransport s s' b e.intertwines p
    M.finite.atP M.finite.away
  change M.finite.product.map (e.pointsContinuousEquiv (FiniteAdeles ℚ)) =
    splitFiniteAmbientMeasure p (M.finite.atP.map (e.pointsContinuousEquiv (BaseField p)))
      (M.finite.away.map f) at hproduct
  rw [hp, haway] at hproduct
  have hfinite := finiteCentralizerCovolumeTransport s s' b e.intertwines
    M.finite.product I.finite.product hproduct Q I.finiteQuotient
  let : M.real.IsHaarMeasure := M.realHaar
  rw [sliceCovolumeFactorization s M.real M.finite.product M.rational Q M.rationalCompatible,
    hfinite]

end Langlands.Shimura.KottwitzGlobal
