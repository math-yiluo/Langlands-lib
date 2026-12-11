import Langlands.BaseChange.Unitary.SimilitudeSplitOrbital
import Langlands.BaseChange.Unitary.SimilitudeUnimodular
import Batteries.Tactic.OpenPrivate

open private centralizerIdEquiv from Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma

/-! # Compatible quotient measures for regular similitude orbital integrals -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Langlands.TraceFormula Langlands.QuotientIntegration

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

/-- Prescribed right-invariant Haar measures on closed twisted centralizers of a unimodular
second-countable group extend to regular orbital measure data. -/
theorem exists_regularOrbitalMeasures_of_centralizer {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (τ : G →* G)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {X : Set G} (m : ∀ x : X, Measure (twistedCentralizer τ (x : G)))
    (hClosed : ∀ x : X, IsClosed (twistedCentralizer τ x.val : Set G))
    (hHaar : ∀ x, (m x).IsHaarMeasure) (hRight : ∀ x, (m x).IsMulRightInvariant) :
    ∃ o : RegularOrbitalMeasures τ μ X, o.centralizer = m := by
  have hquot (x : X) : let _ := hRight x
      CompatibleMeasureExists (twistedCentralizer τ x.val) μ (m x) := by
    let H := twistedCentralizer τ x.val
    let : LocallyCompactSpace H := (hClosed x).locallyCompactSpace
    let : SecondCountableTopology H := IsEmbedding.subtypeVal.secondCountableTopology
    have := hHaar x
    have := hRight x
    exact compatibleMeasureExists H (hClosed x) μ (m x)
  let o : RegularOrbitalMeasures τ μ X :=
    { centralizer := m
      quotient := fun x => (hquot x).choose
      haar := hHaar
      rightInvariant := hRight
      compatible := fun x => (hquot x).choose_spec }
  exact ⟨o, rfl⟩

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]

set_option maxHeartbeats 650000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- The transported ordinary and twisted centralizer Haar measures admit compatible quotient
measures for the hyperspecial ambient normalizations. -/
theorem exists_regularOrbitalMeasures (D : UnramifiedSimilitudeDatum F n) {γ : D.base.G}
    (hγ : D.base.IsRegularSemisimple γ) (μ : Measure (D.base.centralizer γ)) [μ.IsHaarMeasure]
    (hF : ∀ x : {x | D.base.IsStablyConjugate γ x}, {h : D.base.H //
      MulAut.conj h (D.base.matrixUnit γ) = D.base.matrixUnit x.val})
    (hL : ∀ δ : {δ | D.IsNormOf γ δ}, {h : D.upper.H //
      MulAut.conj h (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ.val)}) :
    ∃ (oF : RegularOrbitalMeasures (MonoidHom.id D.base.G) D.base.normalizedHaar
          {x | D.base.IsStablyConjugate γ x})
      (oL : RegularOrbitalMeasures D.action.toMonoidHom D.upper.normalizedHaar {δ | D.IsNormOf γ δ}),
      (∀ x, oF.centralizer x = μ.map
        ((D.base.centralizerConj hγ (hF x).val (hF x).property x.property.1).trans
          (centralizerIdEquiv D.base x.val) : D.base.centralizer γ → _)) ∧
      (∀ δ, oL.centralizer δ = μ.map ⇑(D.twistedCentralizerConj hγ (hL δ).val
        (hL δ).property δ.property.1)) := by
  let : T2Space F := (LocalFieldData.ofInstances F).fieldT2
  let (i : D.extension.I) : T2Space (D.extension.B i) := (D.extension.localData i).fieldT2
  let : SecondCountableTopology D.base.G := D.base.secondCountableTopology_similitudes
  let : SecondCountableTopology D.upper.G := D.upper.secondCountableTopology_similitudes
  have : D.base.normalizedHaar.IsHaarMeasure := by
    unfold SimilitudeModel.normalizedHaar; infer_instance
  have : D.upper.normalizedHaar.IsHaarMeasure := by
    unfold SimilitudeModel.normalizedHaar; infer_instance
  have := D.base.normalizedHaar_isMulRightInvariant
  have := D.upper.normalizedHaar_isMulRightInvariant
  have : μ.IsMulRightInvariant :=
    isMulRightInvariant_of_forall_mul_comm μ (D.base.centralizer_mul_comm hγ)
  let eF x := (D.base.centralizerConj hγ (hF x).val (hF x).property x.property.1).trans
    (centralizerIdEquiv D.base x.val)
  let eL δ := D.twistedCentralizerConj hγ (hL δ).val (hL δ).property δ.property.1
  obtain ⟨oF, hoF⟩ := exists_regularOrbitalMeasures_of_centralizer (MonoidHom.id D.base.G)
    D.base.normalizedHaar (fun x => μ.map (eF x))
    (fun x => by rw [twistedCentralizer_id]; exact D.base.isClosed_centralizer x.val)
    (fun x => (eF x).isHaarMeasure_map μ) (fun x => isMulRightInvariant_map (eF x) μ)
  obtain ⟨oL, hoL⟩ := exists_regularOrbitalMeasures_of_centralizer D.action.toMonoidHom
    D.upper.normalizedHaar (fun δ => μ.map (eL δ))
    (fun δ => D.isClosed_normTwistedCentralizer hγ (hL δ).val (hL δ).property δ.property.1)
    (fun δ => (eL δ).isHaarMeasure_map μ) (fun δ => isMulRightInvariant_map (eL δ) μ)
  exact ⟨oF, oL, fun x => congrFun hoF x, fun δ => congrFun hoL δ⟩

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
