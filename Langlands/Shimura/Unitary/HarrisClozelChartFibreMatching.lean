import Langlands.Shimura.Unitary.HarrisClozelChartOrbitalMeasures
import Langlands.Shimura.Unitary.HarrisClozelDivisionUnitaryCentralizerMeasures

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency true

open NumberField MeasureTheory MeasureTheory.Measure TopologicalSpace Topology
open scoped TensorProduct ENNReal CategoryTheory.MonObj

namespace Langlands.Shimura.HarrisClozel
open Langlands.BaseChange KottwitzLocal KottwitzUnramified TraceFormula UnitaryFundamentalLemma
open Langlands.QuotientIntegration
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open Langlands.Global Langlands.Global.AdelicFunctoriality
open CentralSimpleUnitaryData (unitaryLevel)
attribute [local instance] QuotientIntegration.isMulRightInvariant_map
  transportOrbitSubgroupMeasure_isMulRightInvariant

private theorem map_symm_trans {G H L : Type*} [Group G] [Group H] [Group L]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace L]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableSpace L]
    [BorelSpace G] [BorelSpace H] [BorelSpace L]
    (a : G ≃ₜ* H) (b : G ≃ₜ* L) (m : Measure G) :
    Measure.map (a.symm.trans b) (Measure.map a m) = Measure.map b m := by
  rw [Measure.map_map (show Measurable ⇑(a.symm.trans b) from (a.symm.trans b).continuous.measurable)
    (show Measurable ⇑a from a.continuous.measurable)]
  congr 1
  funext x
  exact congrArg b (a.symm_apply_apply x)


section Abstract

variable {H U : Type*} [Group H] [Group U] [TopologicalSpace H] [TopologicalSpace U]
  [IsTopologicalGroup H] [IsTopologicalGroup U] [MeasurableSpace H] [MeasurableSpace U]
  [BorelSpace H] [BorelSpace U] {τ : H →* H} {j : U →* H} {gamma : U}
  (hθ : ∀ g, τ (τ g) = g) (hp : τ (j gamma) = j gamma)
  (hC : ∀ a b : H, Commute a (j gamma) → Commute b (j gamma) → Commute a b)
  (hj : IsEmbedding j) (hrange : ∀ g, τ g = g → ∃ u, j u = g) (hjθ : ∀ u, τ (j u) = j u)
  {y : H} (hy : y ∈ twistedNormFibre τ (j gamma))

local notation "C" => twistedCentralizer (MonoidHom.id U)

/-- Conjugation transport of a reference normalization determines the measures on both
sides of a norm fibre from a single right invariant Haar measure. -/
theorem exists_fibreNormalization {T : Type*}
    (F : T → ∀ x : U, Measure (C x) → Prop)
    (B : T → ∀ δ : H, Measure (twistedCentralizer τ δ) → Prop)
    (hvol : ∀ m : Measure (C gamma), m.IsHaarMeasure → m.IsMulRightInvariant → ∃ V, F V gamma m)
    (huni : ∀ {V m}, F V gamma m → ∀ {x : U} (h : H), h * j gamma * h⁻¹ = j x →
      ∀ e : C gamma ≃ₜ* C x, (∀ z, j (e z).val = h * j z.val * h⁻¹) → F V x (Measure.map e m))
    (hlin : ∀ {V m}, F V gamma m → ∀ {δ : H} (h : H), h * j gamma * h⁻¹ = δ * τ δ →
      ∀ e : C gamma ≃ₜ* twistedCentralizer τ δ, (∀ z, (e z).val = h * j z.val * h⁻¹) →
        B V δ (Measure.map e m))
    (m : Measure (twistedCentralizer τ y))
    [m.IsHaarMeasure] [m.IsMulRightInvariant] :
    ∃ V : T,
      (∀ δ : H, ∀ hδ : δ ∈ twistedNormFibre τ (j gamma), B V δ
        (transportOrbitSubgroupMeasure (twistedCentralizer_eq_of_mem_twistedNormFibre (θ := τ) (p := j gamma) (y := δ) (y₀ := y)
          hθ hp hC hδ hy) m)) ∧
      (∀ (x : U) (g : H) (hx : j x = g⁻¹ * j gamma * g), F V x
        (Measure.map (fibreCentralizerConjEquiv (θ := τ) (j := j) (p := j gamma) hθ hp hC hy hj hrange hjθ hx) m)) := by
  have h₀ : j gamma = 1⁻¹ * j gamma * 1 := by group
  let a := fibreCentralizerConjEquiv (θ := τ) (j := j) (p := j gamma) hθ hp hC hy hj hrange hjθ h₀
  have ha (z : twistedCentralizer (MonoidHom.id U) gamma) : (a.symm z).val = j z.val := by
    change 1 * j z.val * 1⁻¹ = j z.val
    group
  have : (Measure.map a m).IsHaarMeasure := a.isHaarMeasure_map m
  obtain ⟨V, hV⟩ := hvol (Measure.map a m) inferInstance inferInstance
  refine ⟨V, ?_, ?_⟩
  · intro δ hδ
    have he := twistedCentralizer_eq_of_mem_twistedNormFibre hθ hp hC hδ hy
    let b := subgroupContinuousMulEquiv (ContinuousMulEquiv.refl H)
      (twistedCentralizer τ y) (twistedCentralizer τ δ) (fun x => by rw [he]; rfl)
    have hh : 1 * j gamma * 1⁻¹ = δ * τ δ := by
      rw [one_mul, inv_one, mul_one]
      exact Eq.symm hδ
    have hb (z : twistedCentralizer (MonoidHom.id U) gamma) : ((a.symm.trans b) z).val = 1 * j z.val * 1⁻¹ := by
      change (a.symm z).val = _
      rw [ha]; group
    have hm := hlin hV 1 hh (a.symm.trans b) hb
    rw [map_symm_trans] at hm
    rw [transportOrbitSubgroupMeasure_eq_map]
    exact hm
  · intro x g hx
    let b := fibreCentralizerConjEquiv (θ := τ) (j := j) (p := j gamma) hθ hp hC hy hj hrange hjθ hx
    have hh : g⁻¹ * j gamma * (g⁻¹)⁻¹ = j x := by rw [inv_inv, hx]
    have hb (z : twistedCentralizer (MonoidHom.id U) gamma) : j ((a.symm.trans b) z).val = g⁻¹ * j z.val * (g⁻¹)⁻¹ := by
      change j (b (a.symm z)).val = _
      exact (fibreCentralizerConjEquiv_apply hθ hp hC hy hj hrange hjθ hx (a.symm z)).trans
        (by rw [ha, inv_inv])
    have hm := huni hV g⁻¹ hh (a.symm.trans b) hb
    rw [map_symm_trans] at hm
    exact hm

end Abstract

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K] [Ring A] [Algebra K A] [Algebra E A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n p : ℕ} [Fact p.Prime] {D : CentralSimpleUnitaryData E K A n}
  (c : UnramifiedChart D.toSecondKindInvolution (rationalPrimePlace p) n)

local notation "H" => LinearPoints K n p
local notation "U" => UnitaryPoints p D
local notation "j" => chartUnit c
local notation "τ" => chartTwist c

/-- The stable sum identity at one point for fixed ambient measures and arbitrary
associated centralizer measures. -/
def IsChartOrbitalMatch (gamma : U) (mH : Measure H) (mU : Measure U)
    (φ : H → ℂ) (f : U → ℂ) : Prop :=
  ∀ (rU : ConjugacyRepresentatives (MonoidHom.id U) {x | IsUnitaryStablyConjugate gamma x})
    (rH : ConjugacyRepresentatives τ {δ | IsUnitaryNormOf c gamma δ})
    (oU : RegularOrbitalMeasures (MonoidHom.id U) mU {x | IsUnitaryStablyConjugate gamma x})
    (oH : RegularOrbitalMeasures τ mH {δ | IsUnitaryNormOf c gamma δ})
    (V : UnitaryTangentVolume gamma),
    (∀ i, V.AssociatedUnitaryHaar (rU.rep i : U) (oU.centralizer (rU.rep i))) →
    (∀ i, V.AssociatedLinearHaar c (rH.rep i : H) (oH.centralizer (rH.rep i))) →
    ∑ i, twistedOrbitalIntegral τ (rH.rep i : H) (oH.quotient (rH.rep i)) φ =
      ∑ i, twistedOrbitalIntegral (MonoidHom.id U) (rU.rep i : U) (oU.quotient (rU.rep i)) f

variable {gamma : UnitaryPoints p D}

/-- Restrict regular stable matching to a single regular point. -/
theorem isChartOrbitalMatch_of_regular (hreg : IsUnitaryRegularSemisimple c gamma)
    {f : LevelHecke.LevelHeckeAlgebra ℚ (unitaryLevel c)}
    {φ : LevelHecke.LevelHeckeAlgebra ℚ (linearLevel K n p)}
    (hf : UnitaryRegularStableMatching c f φ) (mH : Measure H) (mU : Measure U)
    [mH.IsHaarMeasure] [mU.IsHaarMeasure] [mH.IsMulRightInvariant] [mU.IsMulRightInvariant]
    (hH : mH (linearLevel K n p : Set H) = 1) (hU : mU (unitaryLevel c : Set U) = 1) :
    IsChartOrbitalMatch c gamma mH mU (complexHeckeFunction φ) (complexHeckeFunction f) := by
  intro rU rH oU oH V h₁ h₂
  have h := (hf gamma hreg).2.2 rU rH mU mH inferInstance inferInstance inferInstance
    inferInstance hU hH oU oH V h₁ h₂
  simpa only [ConjugacyRepresentatives.signedOrbitalIntegral, one_mul] using h.2.2.1.symm

variable (hreg : IsUnitaryRegularSemisimple c gamma)
  (hθ : ∀ g, (chartTwist c) ((chartTwist c) g) = g) (hp : (chartTwist c) ((chartUnit c) gamma) = (chartUnit c) gamma)
  (hC : ∀ a b : LinearPoints K n p, Commute a ((chartUnit c) gamma) → Commute b ((chartUnit c) gamma) → Commute a b)
  (hj : IsEmbedding (chartUnit c)) (hrange : ∀ g, (chartTwist c) g = g → ∃ u, (chartUnit c) u = g) (hjθ : ∀ u, (chartTwist c) ((chartUnit c) u) = (chartUnit c) u)
  {y : LinearPoints K n p} (hy : y ∈ twistedNormFibre (chartTwist c) ((chartUnit c) gamma))

include hreg in
/-- A single choice of volume realizes the fibre normalization at every representative. -/
theorem exists_chartFibreVolume (m : Measure (twistedCentralizer τ y))
    [m.IsHaarMeasure] [m.IsMulRightInvariant] :
    ∃ V : UnitaryTangentVolume gamma,
      (∀ δ : H, ∀ hδ : δ ∈ twistedNormFibre τ (j gamma), V.AssociatedLinearHaar c δ
        (transportOrbitSubgroupMeasure (twistedCentralizer_eq_of_mem_twistedNormFibre (θ := τ) (p := j gamma) (y := δ) (y₀ := y)
          hθ hp hC hδ hy) m)) ∧
      (∀ (x : U) (g : H) (hx : j x = g⁻¹ * j gamma * g), V.AssociatedUnitaryHaar x
        (Measure.map (fibreCentralizerConjEquiv (θ := τ) («j» := j) (p := j gamma) hθ hp hC hy hj hrange hjθ hx) m)) := by
  exact exists_fibreNormalization hθ hp hC hj hrange hjθ hy
    (fun V x m => UnitaryTangentVolume.AssociatedUnitaryHaar (gamma := gamma) V x m)
    (fun V δ m => V.AssociatedLinearHaar c δ m)
    (fun m _ _ => exists_chartTangentVolume gamma c hreg m)
    (fun {_ _} hm {_} h hh e he => associatedUnitaryHaar_map c hreg hm h hh e he)
    (fun {_ _} hm {_} h hh e he => associatedLinearHaar_map c hreg hm h hh e he) m

include hreg in
/-- The chart sum identity gives the trace comparison for every choice of exact fibre
representatives, ordinary conjugators and compatible quotient measures. -/
theorem isStableFibreMatching_of_chart [LocallyCompactSpace U] [SecondCountableTopology U]
    [LocallyCompactSpace H] [SecondCountableTopology H] (ht : Continuous τ)
    (rD : ConjugacyRepresentatives τ (twistedNormFibre τ (j gamma)))
    (rU : ConjugacyRepresentatives (MonoidHom.id U) (conjugateStableSet j (j gamma)))
    (gU : Fin rU.count → H) (hgU : ∀ l, j (rU.rep l : U) = (gU l)⁻¹ * j gamma * gU l)
    {mH : Measure H} {mU : Measure U} [mH.IsHaarMeasure] [mU.IsHaarMeasure]
    [mH.IsMulRightInvariant] [mU.IsMulRightInvariant] {φ : H → ℂ} {f : U → ℂ}
    (hf : IsChartOrbitalMatch c gamma mH mU φ f) :
    IsStableFibreMatching hθ hp hC hj hrange hjθ hy rD rU gU hgU mH mU φ f := by
  intro m _ _ ν ν' hν hν'
  obtain ⟨V, hD, hU⟩ := exists_chartFibreVolume c hreg hθ hp hC hj hrange hjθ hy m
  obtain ⟨oU, oH, hoU, hoH⟩ := exists_chartOrbitalMeasures c ht hreg V mU mH
  let sD := chartNormRepresentatives c hreg hθ rD
  let sU := chartStableRepresentatives c hreg rU
  have h := hf sU sD oU oH V (fun i => hoU (sU.rep i)) (fun k => hoH (sD.rep k))
  refine Eq.trans ?_ (h.trans ?_)
  · refine Finset.sum_congr rfl ?_
    intro k _
    have he := associatedLinearHaar_unique c gamma hreg V (rD.rep k : H) (sD.rep k).2
      _ _ (hD _ (rD.rep k).2) (hoH (sD.rep k))
    have hright := (hD _ (rD.rep k).2).2.1
    have hq := @orbitalMeasures_quotient_eq H _ _ _ _ _ _ _ τ _ ht mH oH (sD.rep k) _ hright he _ (hν k)
    exact congrArg (fun q => twistedOrbitalIntegral τ (rD.rep k : H) q φ) hq.symm
  · refine Finset.sum_congr rfl ?_
    intro l _
    have he := associatedUnitaryHaar_unique c gamma hreg V (rU.rep l : U) (sU.rep l).2
      _ _ (hU _ (gU l) (hgU l)) (hoU (sU.rep l))
    have hright := (hU _ (gU l) (hgU l)).2.1
    have hq := @orbitalMeasures_quotient_eq U _ _ _ _ _ _ _ (MonoidHom.id U) _ continuous_id mU oU (sU.rep l) _ hright he _ (hν' l)
    exact congrArg (fun q => twistedOrbitalIntegral (MonoidHom.id U) (rU.rep l : U) q f) hq

end Langlands.Shimura.HarrisClozel
