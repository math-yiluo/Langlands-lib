import Langlands.Analysis.Local.CompactQuotientDiscreteDecompositionProof
import Langlands.Shimura.Unitary.HarrisUnitaryRealQuotientDifferential
import Langlands.Analysis.Local.QuotientKernelSupport
import Langlands.Analysis.Local.QuotientMass
import Langlands.Analysis.Local.QuotientMeasureExistence
import Langlands.Global.CompactDiscreteQuotientUnimodularityProof
import Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaSpectrum
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! # The right regular representation of a compact norm-one quotient -/

noncomputable section

open MeasureTheory
open scoped ContDiff ENNReal Matrix.Norms.Operator

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Global Langlands.LinearLieGroup Langlands.QuotientIntegration

variable (n : ℕ) (I : Type) [Fintype I] [DecidableEq I] (d : I)

local notation "M" => (I → Matrix (Fin n) (Fin n) ℂ)
local notation "G¹" => HarrisUnitaryGroup n I d

local instance : LocallyCompactSpace (HarrisUnitaryGroup n I d) := by
  let : LocallyCompactSpace M := LocallyCompactSpace.of_finiteDimensional_of_complete ℂ M
  let : LocallyCompactSpace Mˣ := Units.isOpenEmbedding_val.locallyCompactSpace
  exact (isClosed_harrisUnitaryGroup n I d).isClosedEmbedding_subtypeVal.locallyCompactSpace

local instance : PolishSpace (HarrisUnitaryGroup n I d) := by
  let : SecondCountableTopology G¹ := secondCountableTopology_subgroup G¹
  exact polishSpace_of_locallyCompact_group G¹

local instance : MeasurableSpace (HarrisUnitaryGroup n I d) := borel G¹
local instance : BorelSpace (HarrisUnitaryGroup n I d) := ⟨rfl⟩

variable (Δ : Subgroup (HarrisUnitaryGroup n I d))

local notation "Q" => LeftQuotient Δ
local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ

local instance : MeasurableSpace Δ := borel Δ
local instance : BorelSpace Δ := ⟨rfl⟩
local instance : MeasurableSpace (LeftQuotient Δ) := borel Q
local instance : BorelSpace (LeftQuotient Δ) := ⟨rfl⟩

local instance [DiscreteTopology Δ] : (Measure.count : Measure Δ).IsHaarMeasure where
  lt_top_of_isCompact _ h := Measure.count_apply_lt_top.mpr h.finite_of_discrete
  open_pos _ _ h := Measure.count_ne_zero h

private theorem harrisUnitaryQuotientMeasureExists
    (hdisc : DiscreteTopology Δ) (hcompact : CompactSpace Q) :
    CompatibleMeasureExists Δ (Measure.haar : Measure G¹) Measure.count := by
  let := hdisc
  have hΔ : IsDiscrete (Δ : Set G¹) := SetLike.isDiscrete_iff_discreteTopology.mpr hdisc
  let : (Measure.haar : Measure G¹).IsMulRightInvariant :=
    compactDiscreteQuotientHaarRightInvariant G¹ Δ hΔ hcompact
  exact compatibleMeasureExists Δ (Δ.isClosed_of_isDiscrete hΔ) Measure.haar Measure.count

omit [Fintype I] in
private theorem continuous_harrisUnitaryQuotientRightTranslate :
    Continuous (fun p : G¹ × Q => rightTranslate Δ p.1 p.2) := by
  have he : (fun p : G¹ × Q => rightTranslate Δ p.1 p.2) =
      fun p => MulOpposite.op p.1 • p.2 := by
    funext p
    obtain ⟨g, q⟩ := p
    induction q using Quotient.inductionOn with
    | h x => rfl
  rw [he]
  exact continuous_smul.comp ((MulOpposite.continuous_op.comp continuous_fst).prodMk continuous_snd)

private def harrisUnitaryQuotientL2OfMeasure (hdisc : DiscreteTopology Δ)
    (hcompact : CompactSpace Q) (ν : Measure Q)
    (hν : IsCompatible Δ (Measure.haar : Measure G¹) Measure.count ν) :
    HarrisUnitaryQuotientL2 n I d Δ := by
  letI := hcompact
  letI : IsClosed (Δ : Set G¹) :=
    Δ.isClosed_of_isDiscrete (SetLike.isDiscrete_iff_discreteTopology.mpr hdisc)
  letI : ν.Regular := hν.regular
  letI : ν.IsOpenPosMeasure := hν.isOpenPosMeasure
  letI : IsFiniteMeasure ν := ⟨isCompact_univ.measure_lt_top⟩
  let R : G¹ →* (Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν) :=
    { toFun := fun g => (Lp.compMeasurePreservingₗᵢ ℂ _ (hν.right_invariant g)).toContinuousLinearMap
      map_one' := by
        ext f : 1
        change Lp.compMeasurePreserving _ (hν.right_invariant 1) f = f
        have he : (rightTranslate Δ (1 : G¹) : Q → Q) = id := funext (rightTranslate_one Δ)
        simp only [he, Lp.compMeasurePreserving_id_apply]
      map_mul' := by
        intro g k
        ext f : 1
        change Lp.compMeasurePreserving _ (hν.right_invariant (g * k)) f =
          Lp.compMeasurePreserving _ (hν.right_invariant g)
            (Lp.compMeasurePreserving _ (hν.right_invariant k) f)
        have he : (rightTranslate Δ (g * k) : Q → Q) =
            (rightTranslate Δ k : Q → Q) ∘ (rightTranslate Δ g : Q → Q) :=
          funext fun q => (rightTranslate_mul Δ g k q).symm
        simp only [he, Lp.compMeasurePreserving_comp_apply f (hν.right_invariant k)
          (hν.right_invariant g)] }
  have hmem (f : S∞) : MemLp f.val 2 ν :=
    (continuous_harrisUnitarySmoothQuotient Δ f).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace f.val)
  let embed : S∞ →ₗ[ℂ] Lp ℂ 2 ν :=
    { toFun := fun f => (hmem f).toLp f.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hembed (f : S∞) : (embed f : Q → ℂ) =ᵐ[ν] f.val := MemLp.coeFn_toLp (hmem f)
  refine
    { measure := ν
      finite := inferInstance
      rightAction := R
      rightAction_apply := fun g f => Lp.coeFn_compMeasurePreserving f (hν.right_invariant g)
      inner_preserving := ?_
      orbit_continuous := ?_
      smoothEmbedding := embed
      smoothEmbedding_injective := ?_
      smoothEmbedding_apply := hembed
      smoothEmbedding_equivariant := ?_ }
  · intro g f k
    exact (LinearMap.norm_map_iff_inner_map_map (R g).toLinearMap).mp
      (fun x => Lp.norm_compMeasurePreserving x (hν.right_invariant g)) f k
  · intro f
    let r : C(G¹ × Q, Q) := ⟨_, continuous_harrisUnitaryQuotientRightTranslate n I d Δ⟩
    exact (continuous_const (y := f)).compMeasurePreservingLp r.curry.continuous
      hν.right_invariant ENNReal.ofNat_ne_top
  · intro f k he
    have hk : (embed f : Q → ℂ) =ᵐ[ν] k.val := by rw [he]; exact hembed k
    exact Subtype.ext (Measure.eq_of_ae_eq
      ((hembed f).symm.trans hk)
      (continuous_harrisUnitarySmoothQuotient Δ f)
      (continuous_harrisUnitarySmoothQuotient Δ k))
  · intro g f
    apply Lp.ext
    refine (hembed _).trans ?_
    exact ((Lp.coeFn_compMeasurePreserving (embed f) (hν.right_invariant g)).trans
      ((hν.right_invariant g).quasiMeasurePreserving.ae_eq_comp (hembed f))).symm

/-- The right regular representation and the continuous realization of smooth functions
using a finite compatible Haar quotient measure. -/
def harrisUnitaryQuotientL2 (hdisc : DiscreteTopology Δ) (hcompact : CompactSpace Q) :
    HarrisUnitaryQuotientL2 n I d Δ :=
  let h := harrisUnitaryQuotientMeasureExists n I d Δ hdisc hcompact
  harrisUnitaryQuotientL2OfMeasure n I d Δ hdisc hcompact h.choose h.choose_spec

/-- The measure of the compact quotient model satisfies the Weil formula with ambient
Haar measure and subgroup counting measure. -/
theorem harrisUnitaryQuotientL2_isCompatible (hdisc : DiscreteTopology Δ)
    (hcompact : CompactSpace Q) :
    IsCompatible Δ (Measure.haar : Measure G¹) Measure.count
      (harrisUnitaryQuotientL2 n I d Δ hdisc hcompact).measure :=
  (harrisUnitaryQuotientMeasureExists n I d Δ hdisc hcompact).choose_spec

/-- The right regular representation of the compact quotient is a Hilbert sum of
closed irreducible invariant subspaces. -/
theorem harrisUnitaryQuotientL2_discreteDecomposition (hdisc : DiscreteTopology Δ)
    (hcompact : CompactSpace Q) :
    let L := harrisUnitaryQuotientL2 n I d Δ hdisc hcompact
    ∃ A : Set (Submodule ℂ (Lp ℂ 2 L.measure)),
      (∀ P ∈ A, P ≠ ⊥ ∧ IsClosed (P : Set (Lp ℂ 2 L.measure)) ∧
        (∀ g f, f ∈ P → L.rightAction g f ∈ P) ∧
        ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ P →
          IsClosed (T : Set (Lp ℂ 2 L.measure)) →
          (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = P) ∧
      IsHilbertSum ℂ (fun P : A => ↥P.val) (fun P => P.val.subtypeₗᵢ) := by
  let L := harrisUnitaryQuotientL2 n I d Δ hdisc hcompact
  let := hdisc
  have hΔ : IsDiscrete (Δ : Set G¹) := SetLike.isDiscrete_iff_discreteTopology.mpr hdisc
  let : Countable Δ := LeftCosetSpace.countable_of_isDiscrete Δ hΔ
  have hν := harrisUnitaryQuotientL2_isCompatible n I d Δ hdisc hcompact
  let : L.measure.Regular := hν.regular
  obtain ⟨A, hA, hsum, _⟩ := compactQuotientDiscreteDecomposition Δ
    (Δ.isClosed_of_isDiscrete hΔ) Measure.count Measure.haar L.measure hν hcompact
    L.rightAction L.inner_preserving L.orbit_continuous L.rightAction_apply
  exact ⟨A, hA, hsum⟩

end Langlands.Shimura
