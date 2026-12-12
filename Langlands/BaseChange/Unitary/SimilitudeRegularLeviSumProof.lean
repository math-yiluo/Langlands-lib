import Langlands.BaseChange.Unitary.SimilitudeRegularLeviSumOfInputs
import Langlands.BaseChange.Unitary.RegularUnitIntegrability
import Langlands.BaseChange.Unitary.SimilitudeGroupTopology
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription
import Langlands.BaseChange.Unitary.SimilitudeRelativeDiscriminantConj
import Langlands.BaseChange.Unitary.SimilitudeSplitOrbital
import Langlands.BaseChange.OrdinaryRegularProfileRestriction
import Langlands.TraceFormula.SingleOrbitGeometricTrace
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Transport of regular stable sums through a standard Levi -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Topology Langlands.HarmonicAnalysis Langlands.QuotientIntegration
open Langlands.Shimura.KottwitzLocal Langlands.TraceFormula
open scoped BigOperators

open private ordinaryFibre twistedFibre leviOrdinaryFibre leviTwistedFibre
  from Langlands.BaseChange.Unitary.SimilitudeGlobalComparison
open private volumeOneHaar from Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

section Fibres

variable {G H : Type*} [Group G] [Group H]
    {θG : G →* G} {θH : H →* H} {X : Set H} {Y : Set G}
    (j : X → Y)
    (hclass : ∀ x x', IsTwistedConjugate ⊤ θG (j x).val (j x').val ↔
      IsTwistedConjugate ⊤ θH x.val x'.val)

include hclass in
private theorem exists_levi_representatives (rG : ConjugacyRepresentatives θG Y)
    (hsurj : ∀ y : Y, ∃ x : X, IsTwistedConjugate ⊤ θG (j x).val y.val) :
    ∃ rH : ConjugacyRepresentatives θH X,
      ∀ y : Y, ∃ i, IsTwistedConjugate ⊤ θG (j (rH.rep i)).val y.val := by
  choose rep hrep using fun i => hsurj (rG.rep i)
  let rH : ConjugacyRepresentatives θH X :=
    { count := rG.count
      rep := rep
      covers := fun x => by
        obtain ⟨i, hi⟩ := rG.covers (j x)
        exact ⟨i, (hclass _ _).1 ((hrep i).trans hi)⟩
      distinct := fun i k hik => rG.distinct i k
        ((hrep i).symm.trans (((hclass _ _).2 hik).trans (hrep k))) }
  refine ⟨rH, fun y => ?_⟩
  obtain ⟨i, hi⟩ := rG.covers y
  exact ⟨i, (hrep i).trans hi⟩

private def ambientRepresentatives (rH : ConjugacyRepresentatives θH X)
    (hcovers : ∀ y : Y, ∃ i, IsTwistedConjugate ⊤ θG (j (rH.rep i)).val y.val) :
    ConjugacyRepresentatives θG Y where
  count := rH.count
  rep := j ∘ rH.rep
  covers := hcovers
  distinct i k hik := rH.distinct i k ((hclass _ _).1 hik)

end Fibres

section Measures

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {M : Subgroup G}
    [LocallyCompactSpace M] {θG : G →* G} {θM : M →* M}

private def centralizerInclusion (x : M)
    (he : (twistedCentralizer θM x).map M.subtype = twistedCentralizer θG x.val) :
    twistedCentralizer θM x ≃ₜ* twistedCentralizer θG x.val := by
  let j : twistedCentralizer θM x →* twistedCentralizer θG x.val :=
    (M.subtype.comp (twistedCentralizer θM x).subtype).codRestrict _
      (fun z => he ▸ Subgroup.mem_map_of_mem M.subtype z.property)
  have hj : Function.Bijective j := by
    constructor
    · intro z z' e
      have hv := congrArg (Subtype.val : twistedCentralizer θG x.val → G) e
      exact Subtype.ext (Subtype.ext hv)
    · intro z
      have hz : (z : G) ∈ (twistedCentralizer θM x).map M.subtype :=
        he.symm ▸ z.property
      obtain ⟨y, hy, hz⟩ := hz
      exact ⟨⟨y, hy⟩, Subtype.ext hz⟩
  have hind : IsInducing j := by
    have hcomp : IsInducing ((Subtype.val : twistedCentralizer θG x.val → G) ∘ j) := by
      change IsInducing ((Subtype.val : M → G) ∘ (Subtype.val : twistedCentralizer θM x → M))
      exact IsInducing.subtypeVal.comp IsInducing.subtypeVal
    exact (IsInducing.of_comp_iff IsInducing.subtypeVal).mp hcomp
  let e := MulEquiv.ofBijective j hj
  refine { e with
    continuous_toFun := hind.continuous
    continuous_invFun := hind.continuous_iff.mpr ?_ }
  change Continuous (j ∘ e.symm)
  have h : j ∘ e.symm = id := funext e.apply_symm_apply
  rw [h]
  exact continuous_id

private theorem orbitalDescentOnFibre {X : Set M} {Y : Set G}
    (j : X → Y) (hj : ∀ x, (j x).val = x.val.val)
    {μG : Measure G} (oG : RegularOrbitalMeasures θG μG Y)
    (μM : Measure M) [μM.IsHaarMeasure] [μM.IsMulRightInvariant]
    (hClosed : ∀ x : X, IsClosed (twistedCentralizer θG x.val.val : Set G))
    (disc : ℝ) (f : G → ℂ) (fM : M → ℂ)
    (hdesc : ∀ x : X, HasRegularOrbitalDescent M θG θM x.val μG μM disc f fM) :
    ∃ oM : RegularOrbitalMeasures θM μM X,
      (∀ x, (oM.centralizer x).map (fun z => z.val.val) =
        (oG.centralizer (j x)).map Subtype.val) ∧
      (∀ x, Integrable (twistedOrbitFunction θG (j x).val f) (oG.quotient (j x))) ∧
      (∀ x, Integrable (twistedOrbitFunction θM x.val fM) (oM.quotient x)) ∧
      ∀ x, twistedOrbitalIntegral θG (j x).val (oG.quotient (j x)) f =
        (Real.sqrt disc)⁻¹ * twistedOrbitalIntegral θM x.val (oM.quotient x) fM := by
  classical
  let j' (x : X) : Y := ⟨x.val.val, hj x ▸ (j x).property⟩
  have hval (x : X) : j' x = j x := Subtype.ext (hj x).symm
  let e (x : X) := centralizerInclusion x.val (hdesc x).1
  let μ (x : X) : Measure (twistedCentralizer θM x.val) :=
    (oG.centralizer (j' x)).map (e x).symm
  have hHaar (x : X) : (μ x).IsHaarMeasure := by
    let := oG.haar (j' x)
    exact (e x).symm.isHaarMeasure_map _
  have hRight (x : X) : (μ x).IsMulRightInvariant := by
    let := oG.rightInvariant (j' x)
    exact isMulRightInvariant_map (e x).symm _
  have hq (x : X) :
      let _ := hRight x
      CompatibleMeasureExists (twistedCentralizer θM x.val) μM (μ x) := by
    let := hHaar x
    let := hRight x
    have hcomap : (twistedCentralizer θG x.val.val).comap M.subtype =
        twistedCentralizer θM x.val := by
      rw [← (hdesc x).1, Subgroup.comap_map_eq_self_of_injective Subtype.val_injective]
    have hclosed : IsClosed (twistedCentralizer θM x.val : Set M) := by
      rw [← hcomap]
      exact (hClosed x).preimage continuous_subtype_val
    let := hclosed.locallyCompactSpace
    let : SecondCountableTopology M := IsEmbedding.subtypeVal.secondCountableTopology
    let : SecondCountableTopology (twistedCentralizer θM x.val) :=
      IsEmbedding.subtypeVal.secondCountableTopology
    exact compatibleMeasureExists _ hclosed μM (μ x)
  let oM : RegularOrbitalMeasures θM μM X :=
    { centralizer := μ
      quotient := fun x => (hq x).choose
      haar := hHaar
      rightInvariant := hRight
      compatible := fun x => (hq x).choose_spec }
  have hmap (x : X) : (oM.centralizer x).map (fun z => z.val.val) =
      (oG.centralizer (j' x)).map Subtype.val := by
    change Measure.map (fun z => z.val.val) ((oG.centralizer (j' x)).map (e x).symm) = _
    have houter : Measurable (fun z : twistedCentralizer θM x.val => z.val.val) :=
      (continuous_subtype_val.comp continuous_subtype_val).measurable
    have hinner : Measurable (⇑(e x).symm) := (e x).symm.continuous.measurable
    rw [Measure.map_map houter hinner]
    congr 1
    funext z
    exact congrArg Subtype.val ((e x).apply_symm_apply z)
  have hpoint (x : X) :
      Integrable (twistedOrbitFunction θG (j' x).val f) (oG.quotient (j' x)) ∧
      Integrable (twistedOrbitFunction θM x.val fM) (oM.quotient x) ∧
      twistedOrbitalIntegral θG (j' x).val (oG.quotient (j' x)) f =
        (Real.sqrt disc)⁻¹ * twistedOrbitalIntegral θM x.val (oM.quotient x) fM := by
    have hYG : ({x.val.val} : Set G) ⊆ Y := Set.singleton_subset_iff.mpr (j' x).property
    have hXM : ({x.val} : Set M) ⊆ X := Set.singleton_subset_iff.mpr x.property
    exact (hdesc x).2.2 (oG.restrict hYG) (oM.restrict hXM) (hmap x)
  refine ⟨oM, ?_, ?_, fun x => (hpoint x).2.1, ?_⟩
  · intro x
    exact (hmap x).trans (congrArg (fun y : Y => (oG.centralizer y).map Subtype.val) (hval x))
  · intro x
    exact (congrArg (fun y : Y => Integrable (twistedOrbitFunction θG y.val f)
      (oG.quotient y)) (hval x)).mp (hpoint x).1
  · intro x
    exact (congrArg (fun y : Y => twistedOrbitalIntegral θG y.val (oG.quotient y) f)
      (hval x)).symm.trans (hpoint x).2.2

end Measures

section Similitude

variable {F : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (E : UnramifiedSimilitudeDatum.{0, 0, 0, 0, 0, 0} F n)

private local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
private local instance (i : E.extension.I) : T2Space (E.extension.B i) :=
  (E.extension.localData i).fieldT2

set_option maxHeartbeats 8000000 in
/-- Transport the regular representatives and centralizer measures to the
standard Levis, then sum the individual orbital descent identities. -/
theorem similitudeRegularLeviSumDescentOfInputs : SimilitudeRegularLeviSumDescentOfInputs E := by
  classical
  intro hNormalization hHaar hOrd hTw hCT P m hm hFibre f φ hnorm
  obtain ⟨hF, hL, hsurjF, hsurjL, hclassF, hclassL⟩ := hFibre
  obtain ⟨fP, φP, hfP, hφP, hpair⟩ := hCT P f φ hnorm
  refine ⟨fP, φP, hfP, hφP, hpair, ?_⟩
  intro haar haarHaar
  let jF (x : leviOrdinaryFibre E P m) : ordinaryFibre E m.val := ⟨x.val.val, hF x⟩
  let jL (x : leviTwistedFibre E P m) : twistedFibre E m.val := ⟨x.val.val, hL x⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨rF₀⟩, ⟨rL₀⟩⟩ :=
    unramifiedSimilitudeRegularClassDescription E m.val hm
  obtain ⟨rF, hrF⟩ := exists_levi_representatives jF hclassF rF₀ hsurjF
  obtain ⟨rL, hrL⟩ := exists_levi_representatives jL hclassL rL₀ hsurjL
  let a : SimilitudeRegularFibreChoices E m.val :=
    { ordinary := ambientRepresentatives jF hclassF rF hrF
      twisted := ambientRepresentatives jL hclassL rL hrL
      reference := haar
      referenceHaar := haarHaar
      ordinaryFrame := fun y => ⟨y.property.2.choose, y.property.2.choose_spec⟩
      twistedFrame := fun z => ⟨z.property.2.choose, z.property.2.choose_spec⟩ }
  obtain ⟨o⟩ := (hNormalization m.val hm).1 a
  have hdescF (x : leviOrdinaryFibre E P m) :
      HasRegularOrbitalDescent (E.base.standardLevi P) (MonoidHom.id E.base.G)
        (MonoidHom.id (E.base.standardLevi P)) x.val E.base.normalizedHaar (E.base.leviHaar P)
        (E.base.relativeDiscriminantAbs P m) f fP := by
    obtain ⟨_, h, hh, he⟩ := x.property
    have hx : E.base.IsRegularSemisimple x.val.val := by
      rw [SimilitudeModel.IsRegularSemisimple, ← he]
      exact E.base.unitary.isRegularSemisimple_conj hm h
    obtain ⟨g, hg, hd⟩ := hOrd P x.val f hx
    have heq : g = fP := Subtype.ext (hg.trans hfP.symm)
    rw [heq, E.base.relativeDiscriminantAbs_eq_of_blockConj P m x.val h hh he] at hd
    exact hd
  let PL := E.upperLeviShape P
  have hdescL (x : leviTwistedFibre E P m) :
      HasRegularOrbitalDescent (E.upper.standardLevi PL) E.action.toMonoidHom (E.leviAction P)
        x.val E.upper.normalizedHaar (E.upper.leviHaar PL)
        (E.base.relativeDiscriminantAbs P m) φ φP := by
    obtain ⟨g, hg, hd⟩ := hTw P m x.val φ hm x.property
    have heq : g = φP := Subtype.ext (hg.trans hφP.symm)
    exact heq ▸ hd
  have hClosedF (x : leviOrdinaryFibre E P m) :
      IsClosed (twistedCentralizer (MonoidHom.id E.base.G) x.val.val : Set E.base.G) := by
    rw [twistedCentralizer_id]
    exact E.base.isClosed_centralizer x.val.val
  have hClosedL (x : leviTwistedFibre E P m) :
      IsClosed (twistedCentralizer E.action.toMonoidHom x.val.val : Set E.upper.G) := by
    obtain ⟨hν, h, hh⟩ := hL x
    exact E.isClosed_normTwistedCentralizer hm h hh hν
  let : (E.base.leviHaar P).IsHaarMeasure := by
    unfold SimilitudeModel.leviHaar volumeOneHaar
    infer_instance
  let : (E.upper.leviHaar PL).IsHaarMeasure := by
    unfold SimilitudeModel.leviHaar volumeOneHaar
    infer_instance
  let := (hHaar P).1
  let := (hHaar P).2
  obtain ⟨oF, hmapF, hintF, hintLeviF, horbF⟩ :=
    orbitalDescentOnFibre jF (fun _ => rfl) o.ordinary (E.base.leviHaar P)
      hClosedF _ _ _ hdescF
  obtain ⟨oL, hmapL, hintL, hintLeviL, horbL⟩ :=
    orbitalDescentOnFibre jL (fun _ => rfl) o.twisted (E.upper.leviHaar PL)
      hClosedL _ _ _ hdescL
  refine ⟨a, o, rF, rL, oF, oL, Equiv.refl _, Equiv.refl _, rfl,
    fun i => ⟨rfl, hmapF (rF.rep i)⟩, fun i => ⟨rfl, hmapL (rL.rep i)⟩,
    ⟨fun i => hintF (rF.rep i), fun i => hintL (rL.rep i)⟩,
    fun i => hintLeviF (rF.rep i), fun i => hintLeviL (rL.rep i), ?_, ?_⟩
  · simp only [SimilitudeRegularFibreMeasures.ordinarySum,
      ConjugacyRepresentatives.signedOrbitalIntegral, one_mul, Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => horbF (rF.rep i)
  · simp only [SimilitudeRegularFibreMeasures.twistedSum,
      ConjugacyRepresentatives.signedOrbitalIntegral, one_mul, Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => horbL (rL.rep i)

end Similitude

end Langlands.BaseChange.Unitary
