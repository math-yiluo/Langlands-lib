import Langlands.Covering.KazhdanPatterson.KPLeviLevelTest
import Langlands.Covering.KazhdanPatterson.KPLeviDiffuseTrace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTranslateWord

/-! # Insertion of covered Hecke words in central cuts -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 220000
namespace Langlands.KazhdanPatterson.KPTraceCoverData
open _root_.MeasureTheory NumberField IsDedekindDomain KTheory TraceFormula.RestrictedTensor
open Langlands.Global GlobalClassFieldTheory.Reciprocity Langlands.Unramified Langlands.Correspondence
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical CompactlySupported
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] {Γ : Subgroup G} (t : KPTraceCentralTest Γ)
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {r : ℕ}
  {C : KPTraceCoverData hζ (r+1) c} {V : Finset (Global.FinitePlace K)}
  (hV : C.IsUniformOutside V) {q : C.datum.cocycle.Extension →* G}
  (hq : letI := C.topology
        letI := C.datum.adelicTopology
        Continuous q)
local notation "W" => {v // v ∉ V}
local notation "Letter" => W × Fin (r+2) × Bool
set_option allowUnsafeReducibility true in
attribute [local irreducible] kpFinitePlaceTwistedCocycle tameSplit

omit [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] in
include hq in
private theorem continuousLetter (a : Letter) :
    letI := (C.tameSplit a.1.val (hV a.1).1).topology
    Continuous (q.comp (C.twistedEmbedding a.1.val)) := by
  let := C.topology
  let := C.datum.adelicTopology
  let := (C.tameSplit a.1.val (hV a.1).1).topology
  exact hq.comp (C.continuous_twistedEmbedding a.1.val _)

local notation "σ" => fun a : Letter => kpFinitePlaceTwistedCocycle hζ a.1.val c C.hc C.ρ
local notation "D" => fun a : Letter => C.tameSplit a.1.val (hV a.1).1

private abbrev LetterGroup (_ : C.IsUniformOutside V) (a : Letter) := ((σ) a).Extension

private local instance (a : Letter) : TopologicalSpace (LetterGroup hV a) := ((D) a).topology
private local instance (a : Letter) : IsTopologicalGroup (LetterGroup hV a) := ((D) a).isTopologicalGroup
private local instance (a : Letter) : T2Space (LetterGroup hV a) := ((D) a).t2Space
private local instance (a : Letter) : LocallyCompactSpace (LetterGroup hV a) := ((D) a).locallyCompactSpace
private local instance (a : Letter) : SecondCountableTopology (LetterGroup hV a) :=
  localSplit_secondCountableTopology ((σ) a) ((D) a)
private local instance (a : Letter) : MeasurableSpace (LetterGroup hV a) := borel _
private local instance (a : Letter) : BorelSpace (LetterGroup hV a) := ⟨rfl⟩

private def letterMeasure (a : Letter) : Measure (LetterGroup hV a) := Measure.haar
private local instance (a : Letter) : (letterMeasure hV a).IsHaarMeasure := by
  unfold letterMeasure
  infer_instance

private def letterTest (a : Letter) : C_c(LetterGroup hV a,ℂ) := by
  let := ((D) a).topology
  have := ((D) a).isTopologicalGroup
  have := ((D) a).t2Space
  have := ((D) a).locallyCompactSpace
  let : MeasurableSpace ((σ) a).Extension := borel _
  have : BorelSpace ((σ) a).Extension := ⟨rfl⟩
  let U := kpLiftOpenSubgroup ((σ) a) ((D) a)
  have hU := isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized a.1.val (hV a.1).1)
  let μ := letterMeasure hV a
  let f := kpCoverStandardTest ((σ) a) μ U hU (kpFiniteUniformizer a.1.val) a.2.1
  let b := Character.cornerTestFunction μ U hU (if a.2.2 then star f else f)
  exact ⟨⟨b,b.continuous⟩,b.hasCompactSupport⟩

private def letterMap (a : Letter) : C(LetterGroup hV a,G) :=
  ⟨q.comp (C.twistedEmbedding a.1.val),continuousLetter hV hq a⟩

/-- Insert the outside Hecke letters on the left, starting with the last letter.
The compact representative changes while the central data stay fixed. -/
def IsUniformOutside.translateWord (l : List Letter) : KPTraceCentralTest Γ :=
  t.translateWord (letterMeasure hV) (letterMap hV hq) (letterTest hV) l

omit [T2Space G] in
theorem IsUniformOutside.translateWord_centre (l : List Letter) :
    t.ω = (hV.translateWord t hq l).ω ∧ t.μ = (hV.translateWord t hq l).μ :=
  t.translateWord_centre (letterMeasure hV) (letterMap hV hq) (letterTest hV) l

local notation "Y" => fun i => (C.datum.localCocycle i).Extension
local notation "atPlace" => fun a : Letter => (Sum.inl a.1.val : KTheory.NumberFieldPlace K)
local notation "coord" => fun a : Letter => ⇑(C.traceLocalEquiv a.1.val)

/-- Successive convolutions on the local factors, in the original restricted
product coordinates. -/
def IsUniformOutside.insertWord (l : List Letter) (F : ∀ i, (Y) i → ℂ) : ∀ i, (Y) i → ℂ :=
  kpTraceInsertWordAt (G := Y) (letterMeasure hV) atPlace coord (fun a => letterTest hV a) l F

variable [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G]

/-- The full test of the translated cut has the corresponding local product. -/
theorem IsUniformOutside.translateWord_product {F : ∀ i, (Y) i → ℂ}
    (hp : HasKPTestProduct (q.comp C.datum.coverMap) t.full F) (l : List Letter) :
    HasKPTestProduct (q.comp C.datum.coverMap) (hV.translateWord t hq l).full (hV.insertWord l F) := by
  refine HasKPTestProduct.translateWord (G := Y) (K := C.datum.liftedLevel)
    (p := q.comp C.datum.coverMap) (f := F) t (letterMeasure hV) (letterMap hV hq)
    (letterTest hV) atPlace coord ?_ hp l
  intro a x
  change q (C.twistedEmbedding a.1.val x) = _
  unfold twistedEmbedding
  rw [C.traceLocalEquiv_embedding]
  rfl

namespace AdelicUnitaryAction
variable {dg : Measure G} [dg.IsHaarMeasure] {π : C.AdelicUnitaryAction H}
  {T S : H →L[ℂ] H} {t}

omit [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G]
  [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] in
private theorem uniformLetters_integral (R : G →* H →L[ℂ] H) (he : π.action = R.comp q)
    (a : Letter) (x : H) :
    π.uniformLetters hV a x = ∫ g, letterTest hV a g • R (letterMap hV hq a g) x ∂letterMeasure hV a := by
  change (∫ g, letterTest hV a g • π.action (C.twistedEmbedding a.1.val g) x ∂letterMeasure hV a) = _
  rw [he]
  rfl

/-- The translated cut acts by the ordered word on the output of the base cut. -/
theorem HasCutAction.translateWord (hT : π.HasCutAction q t dg T) (l : List Letter) :
    π.HasCutAction q (hV.translateWord t hq l) dg ((l.map (π.uniformLetters hV)).prod ∘L T) := by
  obtain ⟨R,he,hc,hΓ,ht⟩ := hT
  refine ⟨R,he,hc,hΓ,fun y => ?_⟩
  rw [ContinuousLinearMap.comp_apply,ht]
  exact (t.translateWord_action (letterMeasure hV) (letterMap hV hq) (letterTest hV) dg R hc
    (π.uniformLetters hV) (uniformLetters_integral hV hq R he) l y).symm

omit [dg.IsHaarMeasure] [IsTopologicalGroup G] [T2Space G] [CompleteSpace H]
  [LocallyCompactSpace G] [SecondCountableTopology G] [BorelSpace G] in
theorem HasCutAction.unique (hT : π.HasCutAction q t dg T) (hsur : Function.Surjective q)
    (hS : π.HasCutAction q t dg S) : T = S := by
  obtain ⟨R,he,_,_,ht⟩ := hT
  obtain ⟨R',he',_,_,hs⟩ := hS
  have hR : R = R' := by
    ext g : 1
    obtain ⟨a,rfl⟩ := hsur g
    exact DFunLike.congr_fun (he.symm.trans he') a
  subst R'
  exact ContinuousLinearMap.ext fun y => (ht y).trans (hs y).symm

open Langlands.TraceFormula
/-- Changing the compact representative or cutoff while retaining the full
average and central data preserves its action. -/
theorem HasCutAction.of_full_eq [DiscreteTopology Γ] [dg.IsMulRightInvariant] [t.μ.IsHaarMeasure]
    (hT : π.HasCutAction q t dg T) {s : KPTraceCentralTest Γ} (hω : t.ω = s.ω)
    (hm : t.μ = s.μ) (hf : t.full = s.full) : π.HasCutAction q s dg T := by
  obtain ⟨R,he,hc,hΓ,ht⟩ := hT
  refine ⟨R,he,hc,hΓ,fun y => (ht y).trans ?_⟩
  let := discreteTopology_subgroupOf Γ (Subgroup.center G)
  let ρ : Representation ℂ G H :=
    { toFun g := (R g).toLinearMap
      map_one' := by rw [map_one]; rfl
      map_mul' := by intro g h; rw [map_mul]; rfl }
  exact t.integral_cut_eq_of_full_eq ρ (fun g => (R g).continuous) hc hΓ dg s hω hm hf y

end AdelicUnitaryAction
end Langlands.KazhdanPatterson.KPTraceCoverData
