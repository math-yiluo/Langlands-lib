import Langlands.Covering.KazhdanPatterson.KPParabolicTransfer
import Langlands.HarmonicAnalysis.UnitConjugation.CompatibleOrbitalMeasures

/-! # Composition of simultaneous orbital descent -/

noncomputable section
namespace Langlands.KazhdanPatterson

open MeasureTheory Set QuotientIntegration _root_.Topology HarmonicAnalysis
open UnitConjugation UnitConjugation.IdempotentCentralizer

universe u v w z

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A] [TopologicalSpace A]
  [IsTopologicalRing A] [MeasurableSpace Aˣ] [BorelSpace Aˣ]
  {B : Type w} [Ring B] [Algebra F B] [FiniteDimensional F B] [TopologicalSpace B]
  [IsTopologicalRing B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]
  {C : Type z} [Ring C] [Algebra F C] [FiniteDimensional F C] [TopologicalSpace C]
  [IsTopologicalRing C] [MeasurableSpace Cˣ] [BorelSpace Cˣ]

/-- Transfer at one pair of elements with a specified stabilizer equivalence. -/
def KPOrbitalDescentAt (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Algebra F A] [FiniteDimensional F A] [Algebra F B]
    [FiniteDimensional F B] (μA : Measure Aˣ) (μB : Measure Bˣ)
    (T : SchwartzBruhat A → SchwartzBruhat B) (x : B) (y : A)
    (E : conjugationCentralizer x ≃ₜ* conjugationCentralizer y) : Prop :=
      ∀ [MeasurableSpace (LeftQuotient (conjugationCentralizer y))]
        [BorelSpace (LeftQuotient (conjugationCentralizer y))]
        (μH : Measure (conjugationCentralizer y)) [μH.IsHaarMeasure] [μH.IsMulRightInvariant]
        (νA : Measure (LeftQuotient (conjugationCentralizer y))),
        IsCompatible _ μA μH νA → ∀ hA : OrbitalIntegralConverges y νA,
        ∃ (_ : MeasurableSpace (LeftQuotient (conjugationCentralizer x)))
          (_ : BorelSpace (LeftQuotient (conjugationCentralizer x)))
          (μJ : Measure (conjugationCentralizer x)) (_ : μJ.IsHaarMeasure)
          (_ : μJ.IsMulRightInvariant) (νB : Measure (LeftQuotient (conjugationCentralizer x)))
          (hB : OrbitalIntegralConverges x νB), MeasurePreserving E μJ μH ∧
          IsCompatible _ μB μJ νB ∧ ∀ f : SchwartzBruhat A,
            kpLieDelta F x • orbitalDistribution x νB hB (T f) =
              kpLieDelta F y • orbitalDistribution y νA hA f

/-- Along `i`, descend the group Haar measure and all tests simultaneously. At each
ambient regular element in the image the stabilizer identification must lift `i`,
and the quotient measures must give equal normalized orbital integrals. -/
def KPOrbitalDescent (i : B →ₐ[F] A) : Prop :=
  ∀ (μA : Measure Aˣ) [μA.IsHaarMeasure],
    ∃ (μB : Measure Bˣ) (_ : μB.IsHaarMeasure) (T : SchwartzBruhat A → SchwartzBruhat B),
    ∀ x : B, i x ∈ regularSet F A → x ∈ regularSet F B ∧
      ∃ E : conjugationCentralizer x ≃ₜ* conjugationCentralizer (i x),
      (∀ g, (E g).val = Units.map i.toMonoidHom g.val) ∧
      KPOrbitalDescentAt F μA μB T x (i x) E

theorem KPOrbitalDescent.comp {i : B →ₐ[F] A} {j : C →ₐ[F] B}
    (hi : KPOrbitalDescent i) (hj : KPOrbitalDescent j) : KPOrbitalDescent (i.comp j) := by
  intro μA _
  obtain ⟨μB, hμB, T, hT⟩ := hi μA
  obtain ⟨μC, hμC, U, hU⟩ := hj μB
  refine ⟨μC, hμC, U ∘ T, fun x hx => ?_⟩
  obtain ⟨hy, E, he, hE⟩ := hT (j x) hx
  obtain ⟨hz, D, hd, hD⟩ := hU x hy
  refine ⟨hz, D.trans E, fun g => ?_, ?_⟩
  · change (E (D g)).val = _
    rw [he, hd]
    rfl
  unfold KPOrbitalDescentAt at hE hD ⊢
  intro mA hmA μH hμH hμH' νA hA hconv
  obtain ⟨mB, hmB, μJ, hμJ, hμJ', νB, hB, hpres, hcomp, h1⟩ := @hE mA hmA μH hμH hμH' νA hA hconv
  obtain ⟨m, hm, μL, hμL, hμL', νC, hC, hpres', hcomp', h2⟩ := @hD mB hmB μJ hμJ hμJ' νB hcomp hB
  exact ⟨m, hm, μL, hμL, hμL', νC, hC, hpres.comp hpres', hcomp',
    fun f => (h2 (T f)).trans (h1 f)⟩

variable [CharZero F] [IsSemisimpleRing A] [IsModuleTopology F A]
  {e : A} [MeasurableSpace (Subalgebra.centralizer F ({e} : Set A))ˣ]
  [BorelSpace (Subalgebra.centralizer F ({e} : Set A))ˣ]

local notation "Levi" => Subalgebra.centralizer F (Set.singleton e)

/-- Centralizing one idempotent gives simultaneous orbital descent. -/
theorem kpOrbitalDescent_idempotent [IsTopologicalRing Levi] (he : IsIdempotentElem e) :
    KPOrbitalDescent (F := F) (Levi).val := by
  intro μA _
  have : IsSemisimpleRing Levi := isSemisimpleRing_centralizer F he
  have : IsModuleTopology F Levi := UnitConjugation.isModuleTopology_submodule (Levi).toSubmodule
  let : T2Space F := LocalFieldTopology.t2Space F
  let : T2Space Levi := t2Space_of_finiteDimensional F Levi
  let : LocallyCompactSpace Levi := locallyCompactSpace_of_finiteDimensional F Levi
  let : SecondCountableTopology Levi := secondCountableTopology_of_finiteDimensional F Levi
  have hVal := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := Levi)
  let : LocallyCompactSpace Leviˣ := hVal.locallyCompactSpace
  let : SecondCountableTopology Leviˣ := hVal.isEmbedding.secondCountableTopology
  let μB : Measure Leviˣ := Measure.haar
  let : μB.IsMulRightInvariant := unitGroupUnimodularity F Levi μB
  obtain ⟨T, hT⟩ := kpParabolicTransfer F he μA μB
  refine ⟨μB, inferInstance, T, fun x hx => ⟨mem_regularSet_centralizer he x hx,
    conjugationCentralizerEquiv he x hx, conjugationCentralizerEquiv_apply_val he x hx, ?_⟩⟩
  change KPOrbitalDescentAt F μA μB T x (x : A) (conjugationCentralizerEquiv he x hx)
  unfold KPOrbitalDescentAt
  intro _ _ μH _ _ νA hA hconv
  let J := conjugationCentralizer x
  have hJ : IsClosed (J : Set Leviˣ) := isClosed_conjugationCentralizer x
  let : LocallyCompactSpace J := hJ.locallyCompactSpace
  let : SecondCountableTopology J := inferInstanceAs (SecondCountableTopology ↥(J : Set Leviˣ))
  let : MeasurableSpace (LeftQuotient J) := borel _
  let : BorelSpace (LeftQuotient J) := ⟨rfl⟩
  let E := conjugationCentralizerEquiv he x hx
  let μJ := μH.map E.symm
  have : μJ.IsHaarMeasure := E.symm.isHaarMeasure_map μH
  have : μJ.IsMulRightInvariant := isMulRightInvariant_map E.symm μH
  have hpres : MeasurePreserving E μJ μH := by
    refine ⟨E.continuous.measurable, ?_⟩
    change (μH.map E.symm).map E = _
    have hEm : Measurable (E : J → conjugationCentralizer (x : A)) := E.continuous.measurable
    have hEs : Measurable (E.symm : conjugationCentralizer (x : A) → J) := E.symm.continuous.measurable
    rw [Measure.map_map hEm hEs,
      show (E : J → conjugationCentralizer (x : A)) ∘ E.symm = id from funext E.apply_symm_apply,
      Measure.map_id]
  obtain ⟨νB, hB⟩ := compatibleMeasureExists J hJ μB μJ
  obtain ⟨hconvB, h⟩ := hT x hx μH μJ hpres νA νB hA hB hconv
  exact ⟨borel _, ⟨rfl⟩, μJ, inferInstance, inferInstance, νB, hconvB, hpres, hB, h⟩

end Langlands.KazhdanPatterson
