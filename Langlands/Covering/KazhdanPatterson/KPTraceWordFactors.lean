import Langlands.Covering.KazhdanPatterson.KPTraceWordOperators
import Langlands.Covering.KazhdanPatterson.KPTraceLocalWord
import Langlands.Weil.Representation.ContinuityProof

/-! # Local factors of a word of finite spherical tests -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Global Filter KTheory NumberField IsDedekindDomain
open NormalizedTwoCocycle.Extension (inl projection)
open GlobalClassFieldTheory.Reciprocity Langlands.ClassFieldTheory.Global.Artin
open Automorphic CompletionPadic Langlands.Unramified Correspondence TraceFormula HarmonicAnalysis
open scoped Classical
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {r : ℕ}

private theorem central_continuous {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] {χ : Subgroup.center H →* ℂˣ} {J : Subgroup H}
    (ho : IsOpen (J : Set H)) (h : ∀ z, z.val ∈ J → χ z = 1) : Continuous χ := by
  apply Weil.continuous_of_open_kernel
  exact Subgroup.isOpen_mono (H₁ := J.comap (Subgroup.center H).subtype)
    (fun z hz => MonoidHom.mem_ker.mpr (h z hz)) (ho.preimage continuous_subtype_val)

private theorem sigma_center {H : Type*} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
    [MeasurableSpace (Subgroup.center H)] (μ : Measure (Subgroup.center H))
    [IsFiniteMeasureOnCompacts μ] : SigmaFinite μ := by
  have h : IsClosed (Subgroup.center H : Set H) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have : LocallyCompactSpace (Subgroup.center H) := h.locallyCompactSpace
  have : SecondCountableTopology (Subgroup.center H) := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  infer_instance

open KPSphericalCuspidalFamily
attribute [local instance] CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

private theorem coord_cont (v : Global.FinitePlace K) :
    Continuous (kpTraceLinearCoordinate (r := r) v) := by
  let T := fun τ : TopologicalSpace (FiniteLocalGL K (r+1) v) =>
    @Continuous _ _ τ _ (kpTraceLinearCoordinate (r := r) v)
  apply (congrArg T (FiniteAdelicGL.localGL_topology_eq K v (r+1))).mp
  exact Continuous.generalLinearGroup_map (f := (adicComparison v).symm.toRingHom)
    (continuous_adicComparison_symm v)

namespace KPTraceCoverData
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c) {S₀ : Finset (Global.FinitePlace K)}
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "W" => {v // v ∉ S₀}
local notation "A" => Fin (r+2) × Bool
local notation "i" => fun v : W => (Sum.inl v.val : V)
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
local notation "X" => fun v : W => FiniteLocalGL K (r+1) v.val
local notation "μ" => fun v : W => sphericalHaar (padicField v.val) r
local notation "j" => fun v : W => kpTraceLinearCoordinate (r := r) v.val
local notation "b" => fun (v : W) (y : A) => ⇑(kpTraceLinearLetter (v,y))

private local instance (v : Global.FinitePlace K) : SecondCountableTopology (FiniteLocalGL K (r+1) v) :=
  (padicField v).canonicalTopologicalData.generalLinearSecondCountableTopology (r+1)
private local instance (v : Global.FinitePlace K) : T2Space (FiniteLocalGL K (r+1) v) :=
  (padicField v).canonicalTopologicalData.generalLinearT2Space (r+1)
private local instance (v : Global.FinitePlace K) : LocallyCompactSpace (FiniteLocalGL K (r+1) v) :=
  (padicField v).canonicalTopologicalData.generalLinearLocallyCompactSpace (r+1)
private local instance (v : Global.FinitePlace K) : (sphericalHaar (padicField v) r).IsHaarMeasure :=
  sphericalHaar_isHaar (padicField v) r

variable {G : {v // v ∉ S₀} → Type} [∀ w, Group (G w)] [∀ w, TopologicalSpace (G w)]
  [∀ w, IsTopologicalGroup (G w)] [∀ w, MeasurableSpace (G w)] [∀ w, BorelSpace (G w)]
  [∀ w, SecondCountableTopology (G w)] [∀ w, T2Space (G w)] [∀ w, LocallyCompactSpace (G w)]
  (ν : ∀ w, Measure (G w)) [∀ w, (ν w).IsHaarMeasure]
  (U : ∀ w, OpenSubgroup (G w)) (hU : ∀ w, IsCompact (U w : Set (G w)))
  (F : ∀ w, Fin (r+2) → Hecke.HeckeAlgebra.Corner (ν w) (U w) (hU w))
  (a : ∀ w : {v // v ∉ S₀}, G w → (C.datum.localCocycle (.inl w.val)).Extension)
local notation "d" => fun (v : W) (y : A) => ⇑(kpTraceWordTest ν U hU F (v,y))

/-- Orbital matching at one outside coordinate for each local word, acting on
factors already averaged over the full centre. -/
def WordMatch (v : W) (f : (L) ((i) v) → ℂ) (u : B ((i) v) → ℂ) : Prop :=
  ∀ l : List A, kpTraceFiniteMatch C v.val
    (kpTraceInsertWord («X» := fun _ : A => (X) v) (fun _ => (μ) v) (fun _ => (j) v) ((b) v) l f)
    (kpTraceInsertWord («X» := fun _ : A => G v) (fun _ => ν v) (fun _ => a v) ((d) v) l u)

omit [NumberField K] in
private theorem inj : Function.Injective (i) := fun _ _ h => Subtype.ext (Sum.inl.inj h)

theorem wordFactors (v : W) (l : List (W × A))
    [MeasurableSpace (Subgroup.center ((L) ((i) v)))] [MeasurableSpace (Subgroup.center (B ((i) v)))]
    (m : Measure (Subgroup.center ((L) ((i) v)))) (p : Measure (Subgroup.center (B ((i) v))))
    [BorelSpace (Subgroup.center ((L) ((i) v)))] [m.IsHaarMeasure]
    {ξ : Subgroup.center ((L) ((i) v)) →* ℂˣ} {η : Subgroup.center (B ((i) v)) →* ℂˣ}
    (hv : (i) v ∈ kpNumberFieldTamePlaces (K := K) n)
    (hξ : ∀ z, z.val ∈ GeneralLinearGroup.integralSubgroup (Fin (r+1))
      (kpNumberFieldIntegralRings ((i) v)) → ξ z = 1)
    (hη : ∀ z, z.val ∈ (D).liftedLevel ((i) v) → η z = 1)
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (hm : C.WordMatch ν U hU F a v (centerAverage m ξ (f ((i) v))) (centerAverage p η (u ((i) v)))) :
    letI := C.topology
    letI := C.group
    ∀ [BorelSpace (Subgroup.center (B ((i) v)))] [p.IsHaarMeasure],
    Continuous (a v) → kpTraceTensorFactors D C.ε.val f u →
    let f' := kpTraceLinearInsert l f ((i) v)
    let u' := kpTraceCoverInsert ν U hU D F i a l u ((i) v)
    C.LocalTest ((i) v) f' u' ∧ kpTraceFiniteMatch C v.val (centerAverage (G := (L) ((i) v)) m ξ f') (centerAverage p η u') := by
  let := C.topology
  let := C.group
  intro _ _ ha ht f' u'
  obtain ⟨ht₂,hlc,hsc⟩ := kpTrace_place_topology K (r+1) ((i) v)
  obtain ⟨ht₂',hlc',hsc'⟩ := kpTrace_local_cover_topology ((D).localCocycle ((i) v)) (C.proj _)
  have := sigma_center m
  have := sigma_center p
  have hx := central_continuous (GeneralLinearGroup.isOpen_integralSubgroup _ _
    (isOpen_kpNumberFieldIntegralRings ((i) v))) hξ
  have hy := central_continuous (C.tameLevel_compact_open v.val hv).2 hη
  obtain ⟨hf,hf',_,hg,hu,hu',_⟩ := ht
  have el := kpTraceInsertWordAt.place («X» := X) (G := L) μ i inj j b l f v
  have er := kpTraceInsertWordAt.place («X» := G) (G := B) ν i inj a d l u v
  have he := kpTraceInsertWordAt.genuine («D» := D) (fun t : W × A => ν t.1)
    (fun t => (i) t.1) (fun t => a t.1) (fun t => (d) t.1 t.2) hg l
  have hb : ∀ y, Continuous ((b) v y) := fun y => (kpTraceLinearLetter (v,y)).continuous
  have hB : ∀ y, HasCompactSupport ((b) v y) := fun y => (kpTraceLinearLetter (v,y)).hasCompactSupport
  have hd : ∀ y, Continuous ((d) v y) := fun y => (kpTraceWordTest ν U hU F (v,y)).continuous
  have hD : ∀ y, HasCompactSupport ((d) v y) := fun y => (kpTraceWordTest ν U hU F (v,y)).hasCompactSupport
  have hj : Continuous ((j) v) := coord_cont v.val
  constructor
  · have hf₁ : Continuous f' ∧ HasCompactSupport f' := by
      rw [show f' = _ from el]
      exact kpTraceInsertWord.test («X» := fun _ : A => (X) v) (fun _ => (μ) v)
        (fun _ => hj) hb hB (hf _) (hf' _) (kpTracePlaceWord v l)
    have hu₁ : Continuous u' ∧ HasCompactSupport u' := by
      rw [show u' = _ from er]
      exact kpTraceInsertWord.test («X» := fun _ : A => G v) (fun _ => ν v)
        (fun _ => ha) hd hD (hu _) (hu' _) (kpTracePlaceWord v l)
    exact ⟨hf₁.1,hf₁.2,hu₁.1,hu₁.2,he.genuine ((i) v)⟩
  · rw [show f' = _ from el,show u' = _ from er,
      kpTraceInsertWord.center m hx (hf _) (hf' _) _ hj hb hB,
      kpTraceInsertWord.center p hy (hu _) (hu' _) _ ha hd hD]
    exact hm _

/-- An ordered word needs only the local matches at its individual places.
The place excluding exceptional powers and the elliptic place stay fixed. -/
theorem matchingFactors_of_wordMatch [∀ w : V, MeasurableSpace (Subgroup.center ((L) w))]
    [∀ w : V, MeasurableSpace (Subgroup.center (B w))]
    {m : ∀ w : V, Measure (Subgroup.center ((L) w))} {p : ∀ w : V, Measure (Subgroup.center (B w))}
    {ξ : ∀ w : V, Subgroup.center ((L) w) →* ℂˣ} {η : ∀ w : V, Subgroup.center (B w) →* ℂˣ}
    {S : Finset V} {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (ht : C.TameOutside m p ξ η S f u) (hS : ∀ w : W, (i) w ∉ S)
    (h : C.TensorAverages m p ξ η) (hs : ∀ w ∈ S, C.LocalTest w (f w) (u w))
    [∀ w : V, BorelSpace (Subgroup.center ((L) w))] [∀ w, (m w).IsHaarMeasure]
    {v : Global.FinitePlace K} (hv : v ∈ S₀) :
    letI := C.topology
    letI := C.group
    ∀ [∀ w : V, BorelSpace (Subgroup.center (B w))] [∀ w, (p w).IsHaarMeasure],
    let g := fun w => centerAverage (m w) (ξ w) (f w)
    let k := fun w => centerAverage (p w) (η w) (u w)
    C.LocalMatching S v f g u k →
    (∃ x ∈ S₀, kpTraceExceptionalZero (F := (HeightOneSpectrum.adicAbv K x).Completion)
      K n (g (.inl x))) →
    (∀ w, Continuous (a w)) →
    (∀ w : W, C.WordMatch ν U hU F a w (g ((i) w)) (k ((i) w))) →
    ∀ l : List (W × A), C.MatchingFactors m p ξ η (kpTraceLinearInsert l f)
      (kpTraceCoverInsert ν U hU D F i a l u) := by
  let := C.topology
  let := C.group
  intro _ _ g k hm hz ha hw l
  obtain ⟨hfin,hinf,_,he,he'⟩ := hm
  obtain ⟨x,hx,hz⟩ := hz
  let R : Finset V := (l.map (fun t => (i) t.1)).toFinset
  let f' := kpTraceLinearInsert l f
  let u' := kpTraceCoverInsert ν U hU D F i a l u
  have mem (w : V) (hR : w ∈ R) : ∃ y : W, (i) y = w := by
    obtain ⟨t,_,ht'⟩ := List.mem_map.mp (List.mem_toFinset.mp hR)
    exact ⟨t.1,ht'⟩
  have disj (w : V) (hR : w ∈ S) : w ∉ R := by
    intro hr
    obtain ⟨y,rfl⟩ := mem w hr
    exact hS y hR
  have base (y : Global.FinitePlace K) (hy : y ∈ S₀) : Sum.inl y ∉ R := by
    intro hr
    obtain ⟨z,hz'⟩ := mem _ hr
    exact z.property ((Sum.inl.inj hz').symm ▸ hy)
  have away (w : V) (hR : w ∉ R) : f' w = f w ∧ u' w = u w := by
    have hn : ∀ t ∈ l, w ≠ (i) t.1 := fun t htl e => hR
      (List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,htl,e.symm⟩))
    unfold f' u' kpTraceLinearInsert kpTraceCoverInsert
    exact ⟨kpTraceInsertWordAt.away _ _ _ _ l f w hn,kpTraceInsertWordAt.away _ _ _ _ l u w hn⟩
  have atw (w : W) := by
    obtain ⟨htame,hξ,hη,_⟩ := ht _ (hS w)
    exact C.wordFactors ν U hU F a w l (m ((i) w)) (p ((i) w)) htame hξ hη
      (hw w) (ha w) (ht.assemble C h hs)
  refine ⟨S ∪ R,v,?_,?_,?_,?_,?_,?_,?_⟩
  · intro w hn
    have heq := away w (fun hr => hn (Finset.mem_union_right _ hr))
    change _ ∧ _ ∧ _ ∧ f' w = _ ∧ u' w = _
    rw [heq.1,heq.2]
    exact ht w (fun hh => hn (Finset.mem_union_left _ hh))
  · intro w hu
    rcases Finset.mem_union.mp hu with hh | hh
    · have heq := away w (disj w hh)
      change C.LocalTest w (f' w) (u' w)
      rw [heq.1,heq.2]
      exact hs w hh
    obtain ⟨y,rfl⟩ := mem w hh
    exact (atw y).1
  · intro y hy
    rcases Finset.mem_union.mp hy with hh | hh
    · have heq := away _ (disj _ hh)
      dsimp only
      rw [show kpTraceLinearInsert l f _ = _ from heq.1,show kpTraceCoverInsert ν U hU D F i a l u _ = _ from heq.2]
      exact hfin _ hh
    obtain ⟨z,hz'⟩ := mem _ hh
    have hzy : z.val = y := Sum.inl.inj hz'
    subst y
    exact (atw z).2
  · intro y hy
    obtain ⟨s,hs',hm'⟩ := hinf y hy
    refine ⟨s,hs',fun z => ?_⟩
    have heq := away (.inr z) (by
      intro hr
      obtain ⟨_,hh⟩ := mem _ hr
      contradiction)
    dsimp only
    rw [show kpTraceLinearInsert l f _ = _ from heq.1,show kpTraceCoverInsert ν U hU D F i a l u _ = _ from heq.2]
    exact hm' z
  · refine ⟨x,?_⟩
    dsimp only
    rw [show kpTraceLinearInsert l f _ = _ from (away _ (base x hx)).1]
    exact hz
  · rw [show kpTraceLinearInsert l f _ = _ from (away _ (base v hv)).1]
    exact he
  · rw [show kpTraceCoverInsert ν U hU D F i a l u _ = _ from (away _ (base v hv)).2]
    exact he'

end KPTraceCoverData
end Langlands.KazhdanPatterson
