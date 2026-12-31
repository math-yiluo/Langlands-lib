import Langlands.Covering.KazhdanPatterson.KPLeviCutWord

/-! # Discrete and continuous Levi traces of full products with insertions -/
noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 180000
namespace Langlands.KazhdanPatterson.KPTraceCoverData.IsUniformOutside
open _root_.MeasureTheory Filter NumberField IsDedekindDomain KTheory
open Langlands.Global GlobalClassFieldTheory.Reciprocity Langlands.Unramified Langlands.Automorphic
open Langlands.Analysis.OperatorIdeals
open KPSphericalCuspidalFamily TraceFormula.RestrictedTensor Langlands.Correspondence
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {r : ℕ}
  {C : KPTraceCoverData hζ (r+1) c} {V : Finset (Global.FinitePlace K)}
  {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
  {Γ : Subgroup G} (hV : C.IsUniformOutside V) (q : C.datum.cocycle.Extension →* G)
  (F : ∀ i, (C.datum.localCocycle i).Extension → ℂ)
local notation "W" => {v // v ∉ V}
local notation "Word" => List (W × Fin (r+2) × Bool)

/-- A family of compact representatives whose full tests are the products
with outside word insertions, with common central data. -/
def HasWordTests (s : Word → KPTraceCentralTest Γ) : Prop :=
  ∀ l, (s []).ω = (s l).ω ∧ (s []).μ = (s l).μ ∧
    HasKPTestProduct (q.comp C.datum.coverMap) (s l).full (hV.insertWord l F)

variable {q F} (hq : letI := C.topology
                     letI := C.datum.adelicTopology
                     Continuous q)

theorem hasWordTests_translateWord {t : KPTraceCentralTest Γ}
    (hp : HasKPTestProduct (q.comp C.datum.coverMap) t.full F) :
    hV.HasWordTests q F (hV.translateWord t hq) := by
  intro l
  have he := hV.translateWord_centre t hq l
  exact ⟨he.1,he.2,hV.translateWord_product t hq hp l⟩

variable {hV} {s : List ({v // v ∉ V} × Fin (r+2) × Bool) → KPTraceCentralTest Γ}
  (hs : hV.HasWordTests q F s) (hsur : Function.Surjective q) [DiscreteTopology Γ]
  {dg : Measure G} [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [(s []).μ.IsHaarMeasure]
  {f : ∀ i : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K i) → ℂ}
  (hu : C.HasOutsideUnits V f F) (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1)
include hs hq hsur

section One
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {π : C.AdelicUnitaryAction H}

/-- Knowledge of the full products determines the word operators from the empty cut. -/
theorem HasWordTests.action {A B : H →L[ℂ] H} (hA : π.HasCutAction q (s []) dg A)
    (l : Word) (hB : π.HasCutAction q (s l) dg B) :
    B = (l.map (π.uniformLetters hV)).prod ∘L A := by
  have ht := hA.translateWord hV hq l
  have he := hV.translateWord_centre (s []) hq l
  have hp : HasKPTestProduct (q.comp C.datum.coverMap) (s []).full F := (hs []).2.2
  have hf := (hs l).2.2.unique (hsur.comp C.datum.coverMap_surjective)
    (hV.translateWord_product (s []) hq hp l)
  have : (s l).μ.IsHaarMeasure := (hs l).2.1 ▸ (inferInstance : (s []).μ.IsHaarMeasure)
  exact (hB.of_full_eq ((hs l).1.symm.trans he.1) ((hs l).2.1.symm.trans he.2) hf).unique hsur ht

include hu h1 hr
set_option maxHeartbeats 420000
/-- The traces of the inserted cuts on one proper discrete inducing family
give a genuine Levi term, even with a bounded map applied after each cut. -/
theorem HasWordTests.leviTerm [CompactSpace (Global.AdeleQuotient K)]
    {T : List ({v // v ∉ V} × Fin (r+2) × Bool) → H →L[ℂ] H} {D : C.LeviSectionFamily}
    (hd : π.HasDenseSections hV D) (hD : D.IsDiscreteProper)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (hT : ∀ l, π.HasCutAction q (s l) dg (T l)) (ht : IsTraceClass (T [])) (B : H →L[ℂ] H) :
    KPLeviTraceTerm (KPGenuineBlockSystem hζ c) V r (fun l => operatorTrace (B ∘L T l)) := by
  have hp : HasKPTestProduct (q.comp C.datum.coverMap) (s []).full F := (hs []).2.2
  have ha := (hT []).fixed hsur hp hu
  have heq : (fun l => operatorTrace (B ∘L T l)) =
      kpIntertwinedWordTrace (T []) B (π.uniformLetters hV) := by
    funext l
    rw [hs.action hq hsur (hT []) l (hT l)]
    rfl
  rw [heq]
  exact hd.leviTerm h1 hr (T []) B ha hD e he ht
end One

variable {J : Type} [Countable J] {E : J → Type} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, BorelSpace (E i)]
  [∀ i, LocallyCompactSpace (E i)] {H : ∀ i, E i → Type}
  [∀ i x, NormedAddCommGroup (H i x)] [∀ i x, InnerProductSpace ℂ (H i x)]
  [∀ i x, CompleteSpace (H i x)]

include hu h1 hr in
/-- A countable family of interval twists yields a diffuse sum of cut traces.
The cut realization need only hold almost everywhere separately for each word. -/
theorem HasWordTests.diffuse (μ : ∀ i, Measure (E i)) [∀ i, (μ i).IsAddHaarMeasure]
    (π : ∀ i x, C.AdelicUnitaryAction (H i x)) (D : ∀ i, E i → C.LeviSectionFamily)
    (T : ∀ i x, Word → H i x →L[ℂ] H i x) (B : ∀ i x, H i x →L[ℂ] H i x)
    (ht : ∀ i (v : W), IsKPIntervalTwist (fun x => (D i x).parameter v.val))
    (hd : ∀ i, ∀ᵐ x ∂μ i, (π i x).HasDenseSections hV (D i x))
    (hT : ∀ i l, ∀ᵐ x ∂μ i, (π i x).HasCutAction q (s l) dg (T i x l))
    (hc : ∀ i, ∀ᵐ x ∂μ i, IsTraceClass (B i x ∘L T i x []))
    (hi : ∀ i, Integrable (fun x => operatorTrace (B i x ∘L T i x [])) (μ i))
    (hb : Summable fun i => ∫ x, ‖operatorTrace (B i x ∘L T i x [])‖ ∂μ i) (w : W) :
    KPDiffuseWordExpansion V r w (fun l => ∑' i, ∫ x, operatorTrace (B i x ∘L T i x l) ∂μ i) := by
  have hp : HasKPTestProduct (q.comp C.datum.coverMap) (s []).full F := (hs []).2.2
  have ha := fun i => (hT i []).mono fun _ hx => hx.fixed hsur hp hu
  have heq : (fun l => ∑' i, ∫ x, operatorTrace (B i x ∘L T i x l) ∂μ i) =
    (fun l => ∑' i, ∫ x, kpIntertwinedWordTrace (T i x []) (B i x)
      ((π i x).uniformLetters hV) l ∂μ i) := by
    funext l
    refine tsum_congr fun i => integral_congr_ae ?_
    filter_upwards [hT i [],hT i l] with x hx hy
    rw [hs.action hq hsur hx l hy]
    rfl
  rw [heq]
  exact hV.diffuse h1 hr μ π D (fun i x => T i x []) B ht hd ha hc hi hb w

end Langlands.KazhdanPatterson.KPTraceCoverData.IsUniformOutside
