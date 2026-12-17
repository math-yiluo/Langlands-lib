import Langlands.Endoscopy.GenericIntertwining.TwoBlockFamily
import Langlands.Endoscopy.GenericIntertwining.BlockModels

/-! # Whittaker comparison on an exchange of two tempered blocks -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter GeneralLinear NormalizedIntertwining RankinSelberg ProductLeviChamber
open HarmonicAnalysis _root_.Polynomial
open scoped _root_.Topology

universe u v

/-- Retain the maximal scalar when the inducing data need not be stabilized. -/
theorem Lift.Comparison.scaled {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [MeasurableSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    {D E : Parabolic G} {U K : Subgroup G} {χ : U →* ℂˣ}
    {π : ℂ → Representation ℂ D.M V} {w : Lift D E}
    {J R : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))}
    {Ω : ∀ z, Whittaker.functionals U χ (D.ind (π z))}
    {Ωw : ∀ z, Whittaker.functionals U χ (E.ind (w.act (π z)))}
    {C r : ℂ → ℂ} {s b : ℂ} {S A : Set ℂ} {c : JacquetCell U} {ω : Module.Dual ℂ V}
    (h : w.Comparison K π J R (fun z => (Ω z).val) Ωw C r s S)
    (hΩ : c.Continues χ D K π ω Ω S A)
    (hp : Tendsto (C * r) (𝓝[≠] (0 : ℂ)) (𝓝 b)) :
    b • ((Ωw 0).val.comp (R 0).toLinearMap) = (Ω 0).val := by
  apply LinearMap.ext
  intro f₀
  obtain ⟨f, hf, rfl⟩ := hΩ.lifts f₀
  have hg : LocalCoefficientGerm C (fun z => (Ω z).val (f z))
      (fun z => (Ωw z).val (J z (f z))) s := by
    filter_upwards [h.coefficient] with z hcoef
    exact hcoef (f z)
  have ha := hΩ.analytic f hf
  have h₀ := hg.continueOn hΩ.connected h.start hΩ.zero h.meroC ha.meromorphicOn (h.meroJ f hf)
  change b * (Ωw 0).val (R 0 (f 0)) = (Ω 0).val (f 0)
  apply h₀.specialize _ hp (ha 0 hΩ.zero).continuousAt.continuousWithinAt
    (h.regular f hf).continuousWithinAt
  filter_upwards [h.normalization] with z hz
  simp only [Pi.mul_apply, hz, map_smul, smul_eq_mul]

namespace Lift

variable {G : Type u} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] [MeasurableSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V] {D E : Parabolic G}

/-- Whittaker evaluations on a line and analytic inputs for specializing
an unnormalized coefficient equation. -/
structure Evaluations (w : Lift D E) (π : ℂ → Representation ℂ D.M V)
    (J R : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))) (C : ℂ → ℂ) where
  U : Subgroup G
  χ : U →* ℂˣ
  K : Subgroup G
  cell : JacquetCell U
  ω : Module.Dual ℂ V
  Ω : ∀ z, Whittaker.functionals U χ (D.ind (π z))
  Ωw : ∀ z, Whittaker.functionals U χ (E.ind (w.act (π z)))
  S : Set ℂ
  A : Set ℂ
  s : ℂ
  source : cell.Continues χ D K π ω Ω S A
  start : s ∈ S
  coefficient : ∀ᶠ z in 𝓝[≠] s, ∀ f : D.sections (π z), C z * (Ωw z).val (J z f) = (Ω z).val f
  mero : ∀ f : ∀ z, D.sections (π z), Flat D K π f →
    MeromorphicOn (fun z => (Ωw z).val (J z (f z))) S
  regular : ∀ f : ∀ z, D.sections (π z), Flat D K π f →
    ContinuousAt (fun z => (Ωw z).val (R z (f z))) 0

variable {w : Lift D E} {π : ℂ → Representation ℂ D.M V}
    {J R : ∀ z, (D.ind (π z)).IntertwiningMap (E.ind (w.act (π z)))} {C : ℂ → ℂ}

/-- Equation on the original inducing space after normalization. -/
def Evaluations.Equation (x : w.Evaluations π J R C) : Prop :=
  w.WhittakerEquation (π 0) (R 0) (x.Ω 0) (x.Ωw 0)

/-- The version retaining an explicit maximal scalar. -/
def Evaluations.Scaled (x : w.Evaluations π J R C) (b : ℂ) : Prop :=
  b • ((x.Ωw 0).val.comp (R 0).toLinearMap) = (x.Ω 0).val

theorem Evaluations.comparison (x : w.Evaluations π J R C) {r : ℂ → ℂ}
    (hc : MeromorphicOn C x.S)
    (hr : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : D.sections (π z), J z f = r z • R z f) :
    w.Comparison x.K π J R (fun z => (x.Ω z).val) x.Ωw C r x.s x.S :=
  ⟨x.start, x.coefficient, hc, x.mero, hr, x.regular⟩

theorem Evaluations.equation_of_scaled (x : w.Evaluations π J R C) (h : x.Scaled 1) :
    x.Equation := by
  unfold Scaled at h
  rw [one_smul] at h
  exact h

end Lift

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
local instance fieldTopology : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
local instance fieldValuativeRel : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
local instance fieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing F.canonicalTopologicalData
local instance fieldT2 : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
local instance glLocallyCompact (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearLocallyCompactSpace n
local instance glNonarchimedean (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  F.canonicalTopologicalData.generalLinearNonarchimedean n

variable {N : ℕ}

namespace BlockModels

variable {B : BlockShape N} {σ : Equiv.Perm (Fin B.length)}
    {ρ : Blocks.{u,v} F.canonicalTopologicalData B}

/-- Evaluate a block presentation and undo the permutation on its output. -/
def atParameter (P : RationalFamily ρ (permutedBlocks σ ρ) id (permutedParameter σ))
    (s : Fin B.length → ℂ) :
    ((standard F B).ind (leviAction F B ρ s)).IntertwiningMap
      ((standard F (permutedShape B σ)).ind ((weyl F B σ).act (leviAction F B ρ s))) :=
  operator F B σ ρ s (P.value s)

theorem atParameter_smul {J R : RationalFamily ρ (permutedBlocks σ ρ) id (permutedParameter σ)}
    {s : Fin B.length → ℂ} {a : ℂ} (h : J.value s = a • R.value s)
    (f : (standard F B).sections (leviAction F B ρ s)) :
    atParameter J s f = a • atParameter R s f := by
  simp only [atParameter, operator, h, Representation.IntertwiningMap.comp_apply,
    Representation.IntertwiningMap.smul_apply, map_smul]

end BlockModels

namespace TwoBlock

open BlockModels

variable {k : ℕ} {hk : 0 < k} {hkN : k < N}


variable {π : Blocks.{u, max u v} F.canonicalTopologicalData (twoBlock N k hk hkN)}
    {L : Fin 2 → Fin 2 → ℂ[X]} {e : Fin 2 → Fin 2 → ℂˣ × ℤ} {Pd : ℂ[X]}
    {J R : Family π}
    {ψ : UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}

local instance lengthPos : NeZero (twoBlock N k hk hkN).length := inferInstanceAs (NeZero 2)

variable [MeasurableSpace (GeneralLinear N F.Carrier)]

/-- Specialize the evaluations to the actual block families on the line. -/
abbrev Evaluations (J R : Family π) (L : Fin 2 → Fin 2 → ℂ[X])
    (e : Fin 2 → Fin 2 → ℂˣ × ℤ) (Pd : ℂ[X]) :=
  (weyl F (twoBlock N k hk hkN) swap).Evaluations (fun z => leviAction F (twoBlock N k hk hkN) π (line z)) (fun z => atParameter J (line z)) (fun z => atParameter R (line z))
    (gamma F L e Pd)

theorem scaled (x : Evaluations.{u,v} (hk := hk) (hkN := hkN) (π := π) J R L e Pd)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hP : Presentation.{u,v} ψ ν π L e J R)
    (hd : IsBlockPairLPolynomial.{u,v} F ψ ν (contragredientBlock π 0) (π 1) Pd) :
    x.Scaled (reciprocal F (L 0 1) 1 / reciprocal F Pd 1) := by
  have hn := (shifted_ne_zero F L e Pd hπ hP.factors hd).1
  have hl : L 0 1 ≠ 0 := fun h => hn (by simp [reciprocal, h])
  have hm : MeromorphicOn (gamma F L e Pd) x.S := fun z _ =>
    meromorphicAt_polynomialGammaExpression _
      F.canonicalTopologicalData.residueCardinality_gt_one _ _ _ _ z
  have ht := tempered_limit F L e Pd hπ hP.factors hd (C := gamma F L e Pd) .rfl
  refine (x.comparison (r := normalizer F L e) hm ?_).scaled x.source ht
  filter_upwards [hP.normalization hl] with z hz
  exact atParameter_smul hz

theorem whittaker (x : Evaluations.{u,v} (hk := hk) (hkN := hkN) (π := π) J R L e Pd)
    (hπ : ∀ i, (π i).representation.IsIrreducible ∧
      F.canonicalTopologicalData.IsTempered (π i).representation)
    (hP : Presentation.{u,v} ψ ν π L e J R)
    (hd : IsBlockPairLPolynomial.{u,v} F ψ ν (contragredientBlock π 0) (π 1) Pd)
    (he : reciprocal F (L 0 1) 1 = reciprocal F Pd 1) : x.Equation := by
  have hm := scaled x hπ hP hd
  rw [he, div_self (shifted_ne_zero F L e Pd hπ hP.factors hd).2] at hm
  exact x.equation_of_scaled hm

end TwoBlock

end Langlands.Endoscopy.GenericIntertwining
