import Langlands.Covering.KazhdanPatterson.KPSectionPowerPair
import Langlands.Covering.KazhdanPatterson.KPSectionLinearMoments
import Langlands.Covering.KazhdanPatterson.KPTraceOutsideLine
import Langlands.Covering.KazhdanPatterson.KPTraceSmoothTensor

/-! # A uniform finite level for paired sections with odd powers -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open scoped Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open KTheory NumberField Global Filter Function _root_.Topology
open HarmonicAnalysis HarmonicAnalysis.Distribution kpTraceCentreCoordinates
open _root_.MeasureTheory _root_.MeasureTheory.Measure
attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  (C : KPTraceCoverData hζ (r+1) c)
  [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
  (dm : Measure (GeneralLinear (r+1) ℂ)) [IsHaarMeasure dm]
  (R : NumberField.InfinitePlace K → ℝ)
local notation "V" => KTheory.NumberFieldPlace K
local notation "W" => Global.FinitePlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "E" => fun w => (C.datum.localCocycle w).Extension
local notation "D" => C.datum
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
variable {X : Type*} (v : Global.FinitePlace K) (x₀ : X)
  (f : X → ℕ → ∀ w : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K w) → ℂ)
  (u : X → ℕ → ∀ w : KTheory.NumberFieldPlace K, (C.datum.localCocycle w).Extension → ℂ)

/-- Odd archimedean powers with stationary finite factors, varying with the
family index only at `v` and with a common right level there. -/
structure IsPowerSectionFamily : Prop where
  pair : ∀ x i, IsPowerSectionPair C dm R (2*i+1) (f x i) (u x i)
  linear_fixed : ∀ x i (w : W), f x i (.inl w) = f x 0 (.inl w)
  cover_fixed : ∀ x i (w : W), u x i (.inl w) = u x 0 (.inl w)
  linear_away : ∀ (w : W), w ≠ v → ∀ x, f x 0 (.inl w) = f x₀ 0 (.inl w)
  cover_away : ∀ (w : W), w ≠ v → ∀ x, u x 0 (.inl w) = u x₀ 0 (.inl w)
  linear_level : ∀ᶠ k in 𝓝 (1 : (L) (.inl v)), ∀ x g, f x 0 (.inl v) (g*k) = f x 0 (.inl v) g
  cover_level : letI := C.topology
    ∀ᶠ k in 𝓝 (1 : (E) (.inl v)), ∀ x g, u x 0 (.inl v) (g*k) = u x 0 (.inl v) g

namespace IsPowerSectionFamily
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme AdelicGroupPoints GeneralLinearGroupPoints
open scoped CategoryTheory.MonObj
open NormalizedTwoCocycle.Extension (projection)
open IsDedekindDomain CompletionPadic
variable {C dm R v x₀ f u} (h : IsPowerSectionFamily C dm R v x₀ f u)
include h

theorem levels :
    letI := C.topology
    letI := (D).adelicTopology
    let l := fun x => finiteLinearTensor (fun i : W => f x 0 (.inl i))
    let t := fun x => finiteCoverTensor D C.ε.val⁻¹ (fun i : W => u x 0 (.inl i))
    HasCommonRightLevel l ∧ (∀ x, HasCompactSupport (l x)) ∧
    HasCommonRightLevel t ∧ (∀ x, HasCompactSupport (t x)) := by
  let := C.topology
  have := C.group
  exact finiteTensor_levels D C.levels C.proj (f := fun x => f x 0) (u := fun x => u x 0)
    (fun x => (h.pair x 0).2.1) x₀ v h.linear_away h.cover_away (h.pair x₀ 0).2.2.1
    (h.pair x₀ 0).2.2.2 h.linear_level h.cover_level

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
local notation "eGL" => adelicHomeomorph K (r+1)
local notation "j" => kpLinearTestPlace v (kpTraceCompletion v) r
local notation "G" => GeneralLinear (r+1) (HeightOneSpectrum.adicAbv K v).Completion
local notation "J" => adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
  (kpNumberFieldTamePlaces (K := K) n) (r+1)

omit h [IsTotallyComplex K] [MeasurableSpace (GeneralLinear (r+1) ℂ)]
  [BorelSpace (GeneralLinear (r+1) ℂ)] in
variable (n v) in
private theorem linear_coord (g : G) :
    (eGL) (j g) = Q (RestrictedProduct.mulSingle J (.inl v) g) := by
  let e := generalLinearContinuousMulEquiv (kpTraceCompletion v) (kpTraceCompletion.continuous v).1
    (kpTraceCompletion.continuous v).2 (r+1)
  change (eGL) (kpLinearPlaceMap K r v (e.symm g)) = _
  rw [← kpTraceLinearCoordinate.single n v]
  exact congrArg (fun a => Q (RestrictedProduct.mulSingle J (.inl v) a)) (e.apply_symm_apply g)

theorem linear [T2Space (AdelicGL K (r+1))] [∀ w, T2Space ((L) w)]
    (a : X → SchwartzBruhat G) (ha : ∀ x, f x 0 (.inl v) = (a x : G → ℂ)) :
    ∃ k : ℕ → SchwartzBruhat G → AdelicGL K (r+1) → ℂ,
      (∀ x i, k i (a x) = linearTensor Q (f x i)) ∧
      (∀ i, IsSectionExtension Unit j (fun b => k i b ∘ (eGL))) ∧
      (schemeAssembly K (r+1)).HasSectionProducts (F := archLinearPower dm n R)
        (fun i b => k i b ∘ (eGL)) a := by
  let := C.topology
  have := C.group
  let := (D).adelicTopology
  let : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  let k := fun i (b : SchwartzBruhat G) => linearTensor Q (update (f x₀ i) (.inl v) (b : G → ℂ))
  have hk (x : X) (i : ℕ) : k i (a x) = linearTensor Q (f x i) := by
    apply congrArg (linearTensor Q)
    funext w
    cases w with
    | inr w => rw [update_of_ne (by simp),(h.pair x₀ i).1.1,(h.pair x i).1.1]
    | inl w =>
      by_cases hw : w = v
      · subst w; rw [update_self,h.linear_fixed,ha]
      rw [update_of_ne (by simpa using hw),h.linear_fixed,h.linear_fixed x i,h.linear_away w hw x]
  refine ⟨k,hk,?_,?_,?_⟩
  · intro i y
    have hf : ∀ᶠ w in cofinite, ∀ g ∈ (J) w, f x₀ i w g = 1 :=
      (h.pair x₀ i).2.1.2.2.1.mono fun w hw g hg => (hw g).trans (ite_eq_left hg)
    obtain ⟨b,l,hl⟩ := IsSectionExtension.linearTensor (.inl v) Q hf ((eGL) y)
    refine ⟨b,l,fun t p q => ?_⟩
    dsimp only [Function.comp_apply]
    rw [map_mul,map_mul,linear_coord n v p,linear_coord n v q]
    exact hl t p q
  · intro i b
    have ht := (h.pair x₀ i).changeAt v b 0
    have hu := ht.2.1
    obtain ⟨hc,hk'⟩ := kpTrace_linearTensor_test n hu.1 hu.2.1 hu.2.2.1
    obtain ⟨hl,hc',_⟩ := ht.levels v
    refine ⟨hc.comp (eGL).continuous,hk'.comp_homeomorph (eGL).toHomeomorph,_,hl,hc',fun p q => ?_⟩
    dsimp only [Function.comp_apply]
    rw [schemeAssembly_apply]
    exact (ht.1.adelicTensors hu).1 p q
  · obtain ⟨hl,hc,_⟩ := h.levels
    refine ⟨_,hl,hc,fun x i p q => ?_⟩
    dsimp only [Function.comp_apply]
    rw [schemeAssembly_apply,hk]
    have he := ((h.pair x i).1.adelicTensors (h.pair x i).2.1).1 p q
    simp_rw [h.linear_fixed x i] at he
    exact he

open GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "B" => (σ).Extension
local notation "jCover" => kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs

theorem cover [Fintype (rootsOfUnity n K)] (S : LocalSplitData (projection σ)) :
    letI := C.topology
    letI := C.group
    letI := (D).adelicTopology
    letI := S.topology
    ∀ (a : X → SchwartzBruhat B), (∀ x, u x 0 (.inl v) = a x ∘ C.traceLocalHomeomorph v S) →
    ∃ k : ℕ → SchwartzBruhat B → (D).cocycle.Extension → ℂ,
      (∀ x i, k i (a x) = (D).restrictedTensor (u x i)) ∧
      (∀ i, IsSectionExtension (rootsOfUnity n K) jCover (k i)) ∧
      (coverAssembly D C.levels C.proj).HasSectionProducts (F := archCoverPower C dm R) k a := by
  let := C.topology
  have := C.group
  let := (D).adelicTopology
  let := S.topology
  intro a ha
  let e := C.traceLocalHomeomorph v S
  let t := fun b : SchwartzBruhat B => Hecke.TestFunction.pullback e.toHomeomorph b
  let k := fun i b => (D).restrictedTensor (sectionCoverUpdate (.inl v) D C.ε.val (u x₀ i) (t b))
  have hk (x : X) (i : ℕ) : k i (a x) = (D).restrictedTensor (u x i) := by
    have ht : (t (a x) : (E) (.inl v) → ℂ) = u x 0 (.inl v) := (ha x).symm
    have he : IsAntiGenuine (NormalizedTwoCocycle.Extension.inl ((D).localCocycle (.inl v)))
        C.ε.val (t (a x)) := by
      rw [ht]
      exact (h.pair x 0).2.1.2.2.2.1.genuine _
    unfold k
    apply congrArg (fun U => (D).restrictedTensor U)
    rw [sectionCoverUpdate,antiGenuineProjection_eq_self _ _ he,ht]
    funext w
    cases w with
    | inr w => rw [update_of_ne (by simp),(h.pair x₀ i).1.2,(h.pair x i).1.2]
    | inl w =>
      by_cases hw : w = v
      · subst w; rw [update_self,h.cover_fixed x i]
      rw [update_of_ne (by simpa using hw),h.cover_fixed x₀ i,h.cover_fixed x i,h.cover_away w hw x]
  refine ⟨k,hk,?_,?_,?_⟩
  · intro i
    have hj : jCover = ((D).localEmbedding (.inl v)).comp e.symm.toMonoidHom :=
      MonoidHom.ext (C.traceLocalEquiv_embedding v)
    rw [hj]
    exact (IsSectionExtension.coverTensor (.inl v) D C.ε.val
      (h.pair x₀ i).2.1.2.2.2.1).pullback e.symm
  · intro i b
    have ht := (h.pair x₀ i).changeAt v 0 (t b)
    have hu := ht.2.1
    have hs := hu.coverTest D C.levels C.proj (ht.1.smooth ht.2.2.2)
    obtain ⟨_,_,hl,hc⟩ := ht.levels v
    exact ⟨hs.1.1,hs.2.1,_,hl,hc,(ht.1.adelicTensors hu).2⟩
  · obtain ⟨_,_,hl,hc⟩ := h.levels
    refine ⟨_,hl,hc,fun x i p q => ?_⟩
    rw [hk]
    have he := ((h.pair x i).1.adelicTensors (h.pair x i).2.1).2 p q
    simp_rw [h.cover_fixed x i] at he
    exact he

end IsPowerSectionFamily
end Langlands.KazhdanPatterson.KPArchRadial
