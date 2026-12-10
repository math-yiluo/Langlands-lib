import Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma
import Batteries.Tactic.OpenPrivate
import Langlands.BaseChange.Unitary.SimilitudeSplitNorm
import Langlands.BaseChange.Unitary.SimilitudeSplitHaar
import Langlands.Shimura.Unitary.KottwitzSplitChartRegularExtraction
import Langlands.TraceFormula.GeneralLinearBaseChangeLocalMatching
import Langlands.Analysis.Local.QuotientMeasureExistence

open private centralizerIdEquiv from Langlands.BaseChange.Unitary.SimilitudeRegularFundamentalLemma

/-! # Representatives and compatible quotient measures for split similitude matching -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Topology Langlands.TraceFormula Langlands.QuotientIntegration
open Langlands.Shimura.KottwitzLocal (ConjugacyRepresentatives)

namespace Langlands.BaseChange.Unitary

attribute [local instance high] SimilitudeModel.borelMeasurableSpace leftQuotientMeasurableSpace
attribute [local instance] SimilitudeModel.borelSpace leftQuotient_borelSpace

private local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) : BorelSpace H := Subtype.borelSpace _

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- An ordinary regular similitude centralizer is abelian. -/
theorem centralizer_mul_comm [IsTopologicalRing S] [T2Space S] [NeZero n]
    {γ : C.G} (hγ : C.IsRegularSemisimple γ)
    (x y : C.centralizer γ) : x * y = y * x := by
  have hx := C.mem_centralizer_iff.mp x.property
  have hy := C.mem_centralizer_iff.mp y.property
  have hxy := Commute.units_of_val (C.unitary.commute_of_commute_regular hγ hx.units_val hy.units_val)
  apply Subtype.ext
  change x.val * y.val = y.val * x.val
  exact C.matrixUnit_injective (by simpa only [map_mul] using hxy.eq)

namespace SplitCoefficients

variable {C} (P : C.SplitCoefficients)

include P in
/-- Two points in a split stable conjugacy class are conjugate for the identity twist. -/
theorem isTwistedConjugate_of_isStablyConjugate {γ x y : C.G}
    (hx : C.IsStablyConjugate γ x) (hy : C.IsStablyConjugate γ y) :
    IsTwistedConjugate ⊤ (MonoidHom.id C.G) x y := by
  obtain ⟨a, ha⟩ := (P.isStablyConjugate_iff_conj γ x).mp hx
  obtain ⟨b, hb⟩ := (P.isStablyConjugate_iff_conj γ y).mp hy
  refine ⟨a * b⁻¹, Subgroup.mem_top _, ?_⟩
  rw [← ha, ← hb]
  simp only [MonoidHom.id_apply, MulAut.conj_apply]
  group

/-- A split stable class has a representative family with one member. -/
def stableClassRepresentatives (γ : C.G) :
    ConjugacyRepresentatives (MonoidHom.id C.G) {x | C.IsStablyConjugate γ x} := by
  have hγ : C.IsStablyConjugate γ γ := (P.isStablyConjugate_iff_conj γ γ).mpr ⟨1, by simp⟩
  exact ConjugacyRepresentatives.ofSingleClass ⟨γ, hγ⟩ fun y =>
    P.isTwistedConjugate_of_isStablyConjugate hγ y.property

include P in
private theorem secondCountable [SecondCountableTopology S] : SecondCountableTopology C.G := by
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) S) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → S))
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) S)ᵐᵒᵖ :=
    MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology (GeneralLinear n S) :=
    Units.isInducing_embedProduct.secondCountableTopology
  have : SecondCountableTopology Sᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology Sˣ := Units.isInducing_embedProduct.secondCountableTopology
  exact P.groupEquiv.toHomeomorph.secondCountableTopology

end SplitCoefficients

end SimilitudeModel

private theorem exists_orbitalMeasures {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (τ : G →* G)
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    {X : Set G} (m : ∀ x : X, Measure (twistedCentralizer τ (x : G)))
    (hClosed : ∀ x : X, IsClosed (twistedCentralizer τ x.val : Set G))
    (hHaar : ∀ x, (m x).IsHaarMeasure) (hRight : ∀ x, (m x).IsMulRightInvariant) :
    ∃ o : RegularOrbitalMeasures τ μ X, o.centralizer = m := by
  have hquot (x : X) : let _ := hRight x; CompatibleMeasureExists (twistedCentralizer τ x.val) μ (m x) := by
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
  (D : UnramifiedSimilitudeDatum F n) (P : D.base.SplitCoefficients)

local instance : T2Space F := (LocalFieldData.ofInstances F).fieldT2
local instance (i : D.extension.I) : T2Space (D.extension.B i) := (D.extension.localData i).fieldT2

/-- A norm fibre in split coordinates has one twisted class if it is inhabited. -/
def normFibreRepresentatives (γ : D.base.G) :
    ConjugacyRepresentatives D.action.toMonoidHom {δ | D.IsNormOf γ δ} := by
  by_cases h : Nonempty {δ | D.IsNormOf γ δ}
  · let δ := Classical.choice h
    exact ConjugacyRepresentatives.ofSingleClass δ fun x =>
      D.isTwistedConjugate_of_isNormOf P δ.property x.property
  · let : IsEmpty {δ | D.IsNormOf γ δ} := not_nonempty_iff.mp h
    exact ConjugacyRepresentatives.ofIsEmpty

/-- A regular twisted centralizer arising from a norm is closed. Its image in the ambient
matrix group is the conjugate of the closed image of the ordinary centralizer. -/
theorem isClosed_normTwistedCentralizer {γ : D.base.G} {δ : D.upper.G}
    (hγ : D.base.IsRegularSemisimple γ) (h : D.upper.H)
    (hh : MulAut.conj h (D.upper.matrixUnit (D.baseChange γ)) = D.upper.matrixUnit (D.norm δ))
    (hν : D.base.multiplier γ = D.scalarNorm (D.upper.multiplier δ)) :
    IsClosed (D.normTwistedCentralizer δ : Set D.upper.G) := by
  let e := D.twistedCentralizerConj hγ h hh hν
  let c := (Homeomorph.mulLeft h).trans (Homeomorph.mulRight h⁻¹)
  let j (x : D.base.centralizer γ) := c (D.ambientExtend (D.base.matrixUnit x.val))
  have hj : IsClosedEmbedding j := c.isClosedEmbedding.comp (D.isClosedEmbedding_ambientExtend.comp
    (D.base.isClosedEmbedding_matrixUnit.comp (D.base.isClosed_centralizer γ).isClosedEmbedding_subtypeVal))
  have he (x : D.base.centralizer γ) : D.upper.matrixUnit (e x).val = j x := rfl
  have hpre : (D.normTwistedCentralizer δ : Set D.upper.G) = D.upper.matrixUnit ⁻¹' Set.range j := by
    ext x
    constructor
    · intro hx
      exact ⟨e.symm ⟨x, hx⟩, by rw [← he, e.apply_symm_apply]⟩
    · rintro ⟨y, hy⟩
      rw [← he] at hy
      exact D.upper.matrixUnit_injective hy ▸ (e y).property
  rw [hpre]
  exact hj.isClosed_range.preimage D.upper.continuous_matrixUnit

set_option maxHeartbeats 650000 in
/-- The transported ordinary and twisted centralizer Haar measures admit compatible quotient
measures for the split hyperspecial ambient normalizations. -/
theorem exists_splitOrbitalMeasures (P : D.base.SplitCoefficients) {γ : D.base.G}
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
      (∀ δ, oL.centralizer δ = μ.map (D.twistedCentralizerConj hγ (hL δ).val
        (hL δ).property δ.property.1).toMulEquiv.toFun) := by
  let E := D.extension
  let : SecondCountableTopology F := (LocalFieldData.ofInstances F).secondCountableTopology
  let : SecondCountableTopology D.base.G := P.secondCountable
  let (i : E.I) : SecondCountableTopology (E.B i) := (E.localData i).secondCountableTopology
  let : SecondCountableTopology E.L := inferInstanceAs (SecondCountableTopology (∀ i, E.B i))
  let : SecondCountableTopology D.upper.G := (D.upperSplitCoefficients P).secondCountable
  have : D.base.normalizedHaar.IsHaarMeasure := by unfold SimilitudeModel.normalizedHaar; infer_instance
  have : D.upper.normalizedHaar.IsHaarMeasure := by unfold SimilitudeModel.normalizedHaar; infer_instance
  have := D.base_normalizedHaar_isMulRightInvariant P
  have := D.upper_normalizedHaar_isMulRightInvariant P
  have : μ.IsMulRightInvariant :=
    isMulRightInvariant_of_forall_mul_comm μ (D.base.centralizer_mul_comm hγ)
  let eF x := (D.base.centralizerConj hγ (hF x).val (hF x).property x.property.1).trans
    (centralizerIdEquiv D.base x.val)
  let eL δ := D.twistedCentralizerConj hγ (hL δ).val (hL δ).property δ.property.1
  obtain ⟨oF, hoF⟩ := exists_orbitalMeasures (MonoidHom.id D.base.G) D.base.normalizedHaar
    (fun x => μ.map (eF x)) (fun x => by rw [twistedCentralizer_id]; exact D.base.isClosed_centralizer x.val)
    (fun x => (eF x).isHaarMeasure_map μ) (fun x => isMulRightInvariant_map (eF x) μ)
  obtain ⟨oL, hoL⟩ := exists_orbitalMeasures D.action.toMonoidHom D.upper.normalizedHaar
    (fun δ => μ.map (eL δ))
    (fun δ => D.isClosed_normTwistedCentralizer hγ (hL δ).val (hL δ).property δ.property.1)
    (fun δ => (eL δ).isHaarMeasure_map μ) (fun δ => isMulRightInvariant_map (eL δ) μ)
  exact ⟨oF, oL, fun x => congrFun hoF x, fun δ => congrFun hoL δ⟩

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
