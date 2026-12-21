import Langlands.Covering.KazhdanPatterson.KPFibreTraceSeries

/-! # Diffuseness from twisted representations on the fibres -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open MeasureTheory MeasureTheory.Measure Filter
open scoped InnerProductSpace

namespace Langlands.KazhdanPatterson.KPFibreTraceSeries
open Langlands.Global Langlands.Unramified Langlands.BaseChange CompletionPadic
open Langlands.Analysis Langlands.Hecke

variable {K : Type} [Field K] [NumberField K] {r : ℕ}
  [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  {E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
  {D : Type*} [Group D] [TopologicalSpace D] [MeasurableSpace D]
  {X : Type*} [MeasurableSpace X] {ν : Measure X}
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] {J : Type}
variable {m : Measure (InfiniteAdelicGL K (r+1))} [m.IsHaarMeasure]
  {η : Measure D} {U : Subgroup D} {μ : Measure E}
  {H : Submodule ℂ (Lp F 2 ν)} [CompleteSpace H]
  {S : J → Submodule ℂ F} [∀ i, CompleteSpace (S i)] (P : KPFibreTraceSeries m η U μ H S)

/-- A letter of a word on the compressed space, from a local compact-open corner. -/
def corner (i : J) (x : E) {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {μ₀ : Measure G} [μ₀.IsHaarMeasure] [μ₀.IsInvInvariant]
    {L : OpenSubgroup G} {hL : IsCompact (L : Set G)}
    (j : G →* D) (hj : Continuous j) (f : HeckeAlgebra.Corner μ₀ L hL) (b : Bool) :
    kpFibreSections H (S i) →L[ℂ] kpFibreSections H (S i) :=
  kpUnitaryCornerLetter (H := kpFibreSections H (S i)) (G := G)
    (P.action i x j) (P.action_inner i x j) (P.action_continuous i x j hj) f b


variable [Countable J] [SecondCountableTopology D] [BorelSpace D]
  [MeasurableMul D] [η.IsMulLeftInvariant] [SecondCountableTopology H] [SFinite η]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure]
  {V : Finset (Global.FinitePlace K)}

section Linear
open Langlands.Correspondence GeneralLinearResidual UnramifiedTwistHecke GeneralLinear
local notation "W" => {v : Global.FinitePlace K // v ∉ V}
local notation "Letter" => W × Fin (r+2) × Bool
local notation "GLv" => fun v : Global.FinitePlace K => GeneralLinear (r+1) (PadicField.Carrier (padicField v))

private local instance (v : Global.FinitePlace K) : TopologicalSpace (GLv v) :=
  (padicField v).canonicalGeneralLinearTopology (r+1)
private local instance (v : Global.FinitePlace K) : IsTopologicalGroup (GLv v) :=
  (padicField v).canonicalGeneralLinearTopologicalGroup (r+1)
private local instance (v : Global.FinitePlace K) : MeasurableSpace (GLv v) := borel _
private local instance (v : Global.FinitePlace K) : BorelSpace (GLv v) := ⟨rfl⟩
private local instance (v : Global.FinitePlace K) : SecondCountableTopology (GLv v) :=
  (padicField v).canonicalTopologicalData.generalLinearSecondCountableTopology (r+1)
private local instance (v : Global.FinitePlace K) : (sphericalHaar (padicField v) r).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) r
private local instance (v : Global.FinitePlace K) : IsInvInvariant (sphericalHaar (padicField v) r) :=
  sphericalHaar_isInvInvariant (padicField v) r

set_option Elab.async false
/-- Fibrewise generation by ordinary twisted blocks suffices for diffuseness. -/
theorem diffuse_linear (T : J → ∀ v : W, KPLinearBlockTwist (padicField v.val) r E)
    (j : ∀ v : W, GLv v.val →* D) (hj : ∀ v, Continuous (j v))
    (hU : ∀ v : W, ∀ g ∈ sphericalSubgroup (padicField v.val) r, j v g ∈ U)
    (hgen : ∀ i v, ∀ᵐ x ∂μ, (T i v).Generates x (P.fibre i x (j v))) (w : W) :
    KPDiffuseWordExpansion V r w (P.word fun i x (a : Letter) =>
      P.corner i x (j a.1) (hj a.1) (standardHeckeElement (padicField a.1.val) r a.2.1) a.2.2) := by
  have h := P.summable
  refine KPDiffuseWordExpansion.of_linear_twists (V := V) (r := r) (E := fun _ : J => E)
    (H := fun i _ => kpFibreSections H (S i)) (fun _ => μ) (fun i x => P.A i x) P.B T
    (fun i x v => P.action i x (j v)) (fun i x v => P.action_inner i x (j v))
    (fun i x v => P.action_continuous i x (j v) (hj v)) ?_ ?_ ?_ ?_ ?_ w
  · intro i v
    filter_upwards [hgen i v] with x hx
    exact hx.pointwise (H := kpFibreSections H (S i)) (F := S i) (ν := ν)
      (P.pointwise i x (j v)) (P.action_inner i x (j v)) (P.fibre_inner i x (j v))
  · exact fun i v => Eventually.of_forall fun x y g hg => P.fixed i x (j v) g (hU v g hg) y
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end Linear

section Cover
open NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open Langlands.Correspondence
open GeneralLinear.Iwasawa (IsUniformizingElement)
set_option quotPrecheck false
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
local notation "W" => {v : Global.FinitePlace K // v ∉ V}
local notation "Letter" => W × Fin (r+2) × Bool
variable (C : KPTraceCoverData hζ (r+1) c)
local notation "σ₀" => fun w : W => kpFinitePlaceTwistedCocycle hζ w.val c C.hc C.ρ
local notation "Fw" => fun w : W => (HeightOneSpectrum.adicAbv K w.val).Completion

/-- Under Assumption One, generation on the fibres by twisted covering blocks
suffices for diffuseness of the standard covering tests. -/
theorem diffuse_cover (h1 : KPMezoAssumptionOne n (r+1) c)
    (hv : ∀ w : W, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)
    (e : ∀ w : W, FiniteCompletion K w.val ≃+* (Fw) w)
    (he : ∀ w, Continuous (e w) ∧ Continuous (e w).symm)
    (ϖ : ∀ w : W, ((Fw) w)ˣ)
    (hϖ : ∀ w, IsUniformizingElement (ValuativeRel.valuation ((Fw) w)) (ϖ w))
    (T : J → ∀ w : W, C.CoverBlockTwist w.val (hv w) E (ϖ w)) :
    let G := fun w : W => ((σ₀) w).Extension
    let Z := fun w : W => C.tameSplit w.val (hv w)
    let t : ∀ w, TopologicalSpace (G w) := fun w => (Z w).topology
    let tg : ∀ w, IsTopologicalGroup (G w) := fun w => (Z w).isTopologicalGroup
    let t₂ : ∀ w, T2Space (G w) := fun w => by
      have := LocalFieldTopology.generalLinear_t2Space (HeightOneSpectrum.adicAbv K w.val).Completion (r+1)
      exact (Z w).t2Space
    let sc : ∀ w, SecondCountableTopology (G w) := fun w =>
      localSplit_secondCountableTopology ((σ₀) w) (Z w)
    let ms : ∀ w, MeasurableSpace (G w) := fun _ => borel _
    let bs : ∀ w, BorelSpace (G w) := fun _ => ⟨rfl⟩
    ∀ (dm : ∀ w, Measure (G w)) [∀ w, (dm w).IsHaarMeasure],
    let L := fun w : W => kpLiftOpenSubgroup ((σ₀) w) (Z w)
    let hL := fun w : W => isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized w.val (hv w))
    let f := fun w : W => kpCoverStandardTest ((σ₀) w) (dm w) (L w) (hL w) (ϖ w)
    let inv : ∀ w, (dm w).IsInvInvariant := fun w => by
      have := LocalFieldTopology.generalLinear_locallyCompactSpace ((Fw) w) (r+1)
      have : LocallyCompactSpace (G w) := (Z w).locallyCompactSpace
      have : (dm w).IsMulRightInvariant :=
        ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
          (kpCover_modularCharacter ((σ₀) w) (Z w) (kpFinitePlace_natCast_ne_zero w.val)) (dm w)
      exact HarishChandraSchwartz.isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant (dm w)
    ∀ (j : ∀ v, G v →* D) (hj : ∀ v, Continuous (j v)),
    (∀ v : W, ∀ g ∈ L v, j v g ∈ U) →
    (∀ i v, ∀ᵐ x ∂μ, (T i v).Generates (hϖ v) x (P.fibre i x (j v))) → ∀ w : W,
    KPDiffuseWordExpansion V r w (P.word fun i x (a : Letter) =>
      P.corner i x (μ₀ := dm a.1) (L := L a.1) (hL := hL a.1)
        (j a.1) (hj a.1) (f a.1 a.2.1) a.2.2) := by
  intro G Z t tg t₂ sc ms bs dm hdm L hL f inv j hj hU hgen w
  have h := P.summable
  refine KPDiffuseWordExpansion.of_cover_twists (V := V) (r := r) (E := fun _ : J => E)
    (H := fun i _ => kpFibreSections H (S i)) C h1 hv e he ϖ hϖ (fun _ => μ) (fun i x => P.A i x)
    P.B T dm
    (fun i x v => P.action i x (j v)) (fun i x v => P.action_inner i x (j v))
    (fun i x v => P.action_continuous i x (j v) (hj v)) ?_ ?_ ?_ ?_ ?_ w
  · intro i v
    filter_upwards [hgen i v] with x hx
    exact hx.pointwise (H := kpFibreSections H (S i)) (F := S i) (ν := ν)
      (P.pointwise i x (j v)) (P.action_inner i x (j v)) (P.fibre_inner i x (j v))
  · exact fun i v => Eventually.of_forall fun x y g hg => P.fixed i x (j v) g (hU v g hg) y
  · exact h.1
  · exact h.2.1
  · exact h.2.2

end Cover
end Langlands.KazhdanPatterson.KPFibreTraceSeries
