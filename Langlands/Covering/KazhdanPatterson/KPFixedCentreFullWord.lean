import Langlands.Covering.KazhdanPatterson.KPFixedCentreWordMatch
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRestrictedTest
import Langlands.Covering.KazhdanPatterson.KPTraceLinearWordIntegral

/-! # Hecke insertions in restricted products of full central tests -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Hecke.HeckeAlgebra Filter Function Set
open scoped Classical Pointwise

section Local
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasureOnCompacts μ] {j : X → G} {b : X → ℂ}
  {ω : Subgroup.center G →* ℂˣ} {f : G → ℂ}

/-- Insertion of a compactly supported test preserves the central character
and compactness of support modulo the centre. -/
theorem IsKPFullTest.insert (hf : IsKPFullTest ω f)
    (hj : Continuous j) (hb : Continuous b) (hc : HasCompactSupport b) :
    IsKPFullTest ω (kpTraceInsert μ j b f) := by
  refine ⟨?_, ?_, ?_⟩
  · apply continuousOn_univ.mp
    unfold kpTraceInsert
    apply continuousOn_integral_of_compact_support hc.isCompact
    · exact ((hb.comp continuous_snd).mul
        (hf.1.comp ((hj.comp continuous_snd).inv.mul continuous_fst))).continuousOn
    intro g x _ hx
    rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
  · intro z g
    unfold kpTraceInsert
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    rw [← mul_assoc, Subgroup.mem_center_iff.mp z.property, mul_assoc, hf.2.1, mul_left_comm]
  obtain ⟨S,hS,hs⟩ := hf.2.2
  refine ⟨(j '' tsupport b) * S, (hc.isCompact.image hj).mul hS, ?_⟩
  intro g hg
  obtain ⟨x,hx⟩ := exists_ne_zero_of_integral_ne_zero
    (show (∫ x, b x * f ((j x)⁻¹ * g) ∂μ) ≠ 0 from hg)
  obtain ⟨hx, hg'⟩ := mul_ne_zero_iff.mp hx
  obtain ⟨z,y,hy,he⟩ := hs _ hg'
  refine ⟨z,j x * y,⟨j x,⟨x,subset_tsupport _ hx,rfl⟩,y,hy,rfl⟩,?_⟩
  rw [← mul_assoc, ← Subgroup.mem_center_iff.mp z.property, mul_assoc, ← he, mul_inv_cancel_left]

theorem IsKPFullTest.insertWord (hf : IsKPFullTest ω f) (hj : Continuous j)
    {I : Type*} {d : I → X → ℂ} (hd : ∀ i, Continuous (d i)) (hc : ∀ i, HasCompactSupport (d i))
    (l : List I) : IsKPFullTest ω (kpTraceInsertWord (X := fun _ : I => X)
      (fun _ => μ) (fun _ => j) d l f) := by
  induction l with
  | nil => exact hf
  | cons i l ih => exact ih.insert μ hj (hd i) (hc i)
end Local

section Replace
variable {W I : Type*} {G : I → Type*} (e : W ↪ I) (S : Finset W)
  (f : ∀ i, G i → ℂ) (g : ∀ w, G (e w) → ℂ)

/-- Replace the factors at a finite set of coordinates indexed by an embedding. -/
def kpReplaceFactors (i : I) : G i → ℂ :=
  if h : ∃ w ∈ S, e w = i then h.choose_spec.2 ▸ g h.choose else f i

theorem kpReplaceFactors.away {i : I} (hi : i ∉ S.map e) :
    kpReplaceFactors e S f g i = f i := by
  exact dite_eq_right (fun h => hi (Finset.mem_map.mpr h))

theorem kpReplaceFactors.at_place {w : W} (hw : w ∈ S) :
    kpReplaceFactors e S f g (e w) = g w := by
  have h : ∃ v ∈ S, e v = e w := ⟨w, hw, rfl⟩
  rw [kpReplaceFactors, dite_eq_left h]
  have hcongr : ∀ u (hu : e u = e w), (hu ▸ g u : G (e w) → ℂ) = g w := by
    intro u hu
    obtain rfl := e.injective hu
    rfl
  exact hcongr _ h.choose_spec.2

variable [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  {K : ∀ i, Subgroup (G i)} {ω : ∀ i, Subgroup.center (G i) →* ℂˣ}

theorem IsKPRestrictedTest.replaceFactors (hf : IsKPRestrictedTest K ω f)
    (hg : ∀ w ∈ S, IsKPFullTest (ω (e w)) (g w)) :
    IsKPRestrictedTest K ω (kpReplaceFactors e S f g) := by
  constructor
  · intro i
    by_cases hi : i ∈ S.map e
    · obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hi
      rw [kpReplaceFactors.at_place e S f g hw]
      exact hg w hw
    rw [kpReplaceFactors.away e S f g hi]
    exact hf.full i
  · filter_upwards [hf.level, (S.map e).finite_toSet.compl_mem_cofinite] with i hi ho
    rw [kpReplaceFactors.away e S f g ho]
    exact hi
end Replace

namespace KPTraceCoverData
open KTheory NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open Global Automorphic CompletionPadic Correspondence Unramified KPSphericalCuspidalFamily
open Langlands.ClassFieldTheory.Global.Artin
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : Global.FinitePlace K)
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "B" => (C.datum.localCocycle (.inl v)).Extension
local notation "E" => padicField v
local notation "X" => FiniteLocalGL K (r+1) v
local notation "L" => Fin (r+2) × Bool
private local instance (r : ℕ) : T2Space (FiniteLocalGL K (r+1) v) :=
  (E).canonicalTopologicalData.generalLinearT2Space (r+1)
private local instance (r : ℕ) : (sphericalHaar E r).IsHaarMeasure := sphericalHaar_isHaar E r

/-- Linear word insertion preserves the full test condition. -/
theorem linearWordFactor_full {ω : Subgroup.center G →* ℂˣ} {f : G → ℂ}
    (hf : IsKPFullTest ω f) (l : List L) : IsKPFullTest ω (linearWordFactor v l f) := by
  have hj : Continuous (kpTraceLinearCoordinate (r := r) v) := by
    let P := fun τ : TopologicalSpace X => @Continuous _ _ τ _ (kpTraceLinearCoordinate (r := r) v)
    apply (congrArg P (FiniteAdelicGL.localGL_topology_eq K v (r+1))).mp
    exact Continuous.generalLinearGroup_map (f := (adicComparison v).symm.toRingHom)
      (continuous_adicComparison_symm v)
  let b : L → SchwartzBruhat X := fun z =>
    let a := standardHeckeElement E r z.1
    HeckeAlgebra.toTestFunction _ (Corner.toHeckeAlgebra (sphericalHaar E r)
      (sphericalOpenSubgroup E r) (sphericalOpenSubgroup_isCompact E r) (if z.2 then star a else a))
  exact hf.insertWord (sphericalHaar E r) hj (fun z => (b z).continuous)
    (fun z => (b z).hasCompactSupport) l

/-- Every covered operator under consideration preserves the full test condition. -/
theorem IsTameWordOperator.full {T : List L → (B → ℂ) → B → ℂ} (hT : C.IsTameWordOperator v T)
    {ω : Subgroup.center B →* ℂˣ} {f : B → ℂ} (l : List L) :
    letI := C.topology
    IsKPFullTest ω f → IsKPFullTest ω (T l f) := by
  obtain ⟨hv, ϖ, _, _, μ, hμ, rfl⟩ := hT
  let D := C.tameSplit v hv
  let := C.topology
  have := C.group
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.generalLinear_t2Space F (r+1)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (r+1)
  have := D.locallyCompactSpace
  have := localSplit_secondCountableTopology σ D
  have := D.t2Space
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  have : μ.IsMulRightInvariant := ModularCharacter.isMulRightInvariant_of_modularCharacter_eq_one
    (kpCover_modularCharacter σ D (kpFinitePlace_natCast_ne_zero v)) μ
  have := HarishChandraSchwartz.isInvInvariant_of_isMulLeftInvariant_of_isMulRightInvariant μ
  let J := kpLiftOpenSubgroup σ D
  have hJ : IsCompact (J : Set (σ).Extension) := isCompact_kpLiftOpenSubgroup (C.tameSplit_normalized v hv)
  let a : SchwartzBruhat (σ).Extension := Corner.toHeckeAlgebra μ J hJ
    (kpCornerWord (kpCoverStandardTest σ μ J hJ ϖ) l)
  intro hf
  exact hf.insert μ (C.traceLocalHomeomorph v D).symm.continuous a.continuous a.hasCompactSupport

variable {V : Finset (Global.FinitePlace K)}
local notation "W" => {v // v ∉ V}
local notation "P" => KTheory.NumberFieldPlace K
local notation "i" => (⟨fun w : W => Sum.inl w.val, Sum.inl_injective.comp Subtype.val_injective⟩ : W ↪ P)
local notation "Y" => fun t => GeneralLinear (r+1) (KTheory.placeCompletion K t)
local notation "A" => fun w : W => FiniteLocalGL K (r+1) w.val
local notation "m" => fun w : W => sphericalHaar (padicField w.val) r
local notation "p" => fun w : W => kpTraceLinearCoordinate (r := r) w.val
local notation "b" => fun (w : W) (z : L) => ⇑(kpTraceLinearLetter (w,z))

/-- The ordered global insertion can be made as a finite replacement of
local factors, including when some letters are repeated. -/
theorem linearInsert_eq_replaceFactors (l : List (W × L)) (S : Finset W)
    (hS : ∀ t ∈ l, t.1 ∈ S) (f : ∀ t : P, (Y) t → ℂ) :
    kpTraceLinearInsert l f = kpReplaceFactors i S f
      (fun w => linearWordFactor w.val (kpWordAt w l) (f (.inl w.val))) := by
  funext t
  by_cases ht : t ∈ S.map i
  · obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp ht
    erw [kpReplaceFactors.at_place i S f _ hw, kpWordAt_eq_placeWord]
    exact kpTraceInsertWordAt.place («X» := A) («G» := Y) m i (i).injective p b l f w
  erw [kpReplaceFactors.away i S f _ ht]
  exact kpTraceInsertWordAt.away («X» := fun z : W × L => (A) z.1) («G» := Y)
    (fun z => (m) z.1) (fun z => (i) z.1) (fun z => (p) z.1) (fun z => (b) z.1 z.2)
    l f t (fun z hz he => ht (Finset.mem_map.mpr ⟨z.1,hS z hz,he.symm⟩))

end KPTraceCoverData
end Langlands.KazhdanPatterson
