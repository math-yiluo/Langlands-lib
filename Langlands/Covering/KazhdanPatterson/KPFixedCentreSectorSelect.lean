import Langlands.Covering.KazhdanPatterson.KPFixedCentreSectorFiber
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTameTarget

/-! # Selecting an outside lift on a prescribed family -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter Langlands.Global Langlands.Analysis Langlands.Analysis.OperatorIdeals
open NormalizedTwoCocycle.Extension (inl projection)
attribute [local instance] trivialCoefficientAction

open Langlands.Unramified Langlands.Correspondence KPSphericalCuspidalFamily
open scoped Classical
set_option maxHeartbeats 1600000
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n] {A : Type} [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) (r + 1)) A}
  [∀ i, TopologicalSpace (D.localCocycle i).Extension]
  {σ : RationalGL K (r+1) →* D.cocycle.Extension}
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}

local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "H" => Lp ℂ 2 ν
local notation "π" => kpSplitCentreQuotientAction D ν hν

private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology

variable {Ω : Subgroup.center D.cocycle.Extension →* ℂˣ} {ε : A →* ℂˣ}
  {C : Set (Submodule ℂ (Lp ℂ 2 ν))}
  [Finite A] [∀ i, IsTopologicalGroup (D.localCocycle i).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v))) (hA : ∀ a : A, a ^ n = 1)

variable [IsTopologicalGroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [T2Space (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [LocallyCompactSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [SecondCountableTopology (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [MeasurableSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  [BorelSpace (D.cocycle.Extension ⧸ kpSplitCentreLift D)]
  {Γ : Subgroup (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {t : KPTraceCentralTest Γ} {dg : Measure (D.cocycle.Extension ⧸ kpSplitCentreLift D)}
  {F : ∀ i, (D.localCocycle i).Extension → ℂ}
variable [dg.IsHaarMeasure] [dg.IsMulRightInvariant] [DiscreteTopology Γ]
  (hC : IsKPSectorExpansion hν ε Ω C)
  (hε : ∀ a, Ω ⟨inl D.cocycle a, D.cocycle.inl_mem_center a⟩ = ε a)
  (hw : ∀ (z : Subgroup.center D.cocycle.Extension)
    (y : Subgroup.center (D.cocycle.Extension ⧸ kpSplitCentreLift D)),
    QuotientGroup.mk' (kpSplitCentreLift D) z.val = y.val → t.ω y = Ω z)
variable [IsFiniteMeasure ν] [t.μ.IsHaarMeasure]
  [DiscreteTopology (Γ.subgroupOf (Subgroup.center (D.cocycle.Extension ⧸ kpSplitCentreLift D)))]
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K (r+1) γ)

variable [CompactSpace (AdeleQuotient K)] {V : Finset (FinitePlace K)}
local notation "W" => {v // v ∉ V}
local notation "I" => kpTraceLinearIndex r V
local notation "P" => W → Eigenvalues (r + 1)
variable {f : ∀ w : {v // v ∉ V}, List (Fin (r+2) × Bool) → (D.localCocycle (Sum.inl w.val)).Extension → ℂ}
  {a : kpTraceLinearIndex r V → ℂ} {d : ℂ} {T : Lp ℂ 2 ν →L[ℂ] Lp ℂ 2 ν}

open Langlands.TraceFormula CompletionPadic
attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

private local instance (w : W) : Semiring (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance
private local instance (w : W) : Algebra ℂ (SphericalHeckeAlgebra (padicField w.val) r) := inferInstance

/-- A local word system for which the specified parameter detects a condition
on the supported summands in a fixed sector. -/
def IsKPSectorSelector (hν : IsKPQuotientRightInvariant D σ ν) (ε : A →* ℂˣ)
    (Ω : Subgroup.center D.cocycle.Extension →* ℂˣ) (v : FinitePlace K)
    (b : (D.localCocycle (.inl v)).Extension → ℂ)
    (g : List (Fin (r+2) × Bool) → (D.localCocycle (.inl v)).Extension → ℂ)
    (p : Eigenvalues (r+1)) (L : Submodule ℂ H → Prop) : Prop :=
  ∃ u : Submodule ℂ H → Eigenvalues (r+1), IsKPTameWordSystem hν ε (.inl v) b g
    (fun X => standardHeckeScalar (padicField v) (u X)) ∧
  ∀ X, IsKPDiscreteAutomorphicRepresentation ν hν ε X → HasKPCentralAction ν hν Ω X →
    HasKPLiftedSupport hν X (.inl v) → (L X ↔ u X = p)

private theorem sum_indicator {B : Type} {L R : B → Prop} {b : B → ℂ} {z : ℂ}
    (hs : HasSum (fun j : Subtype R => b j.val) z) (he : ∀ j, b j ≠ 0 → (L j ↔ R j)) :
    HasSum (fun j => if L j then b j else 0) z := by
  let e : Subtype R → B := Subtype.val
  have hi : Function.Injective e := Subtype.val_injective
  refine (hi.hasSum_iff ?_).mp ?_
  · intro j hj
    by_cases h : b j = 0
    · simp [h]
    rw [ite_eq_right fun hl => hj ⟨⟨j, (he j h).mp hl⟩, rfl⟩]
  refine hs.congr_fun fun j => ?_
  by_cases h : b j.val = 0
  · simp [e,h]
  exact ite_eq_left ((he j.val h).mpr j.property)

include hOpen hπ hA hC hε hw hσ in
/-- Recover an outside condition on the original family. The selection of
this family must include every contributing summand satisfying the condition. -/
theorem HasKPSectorWordTraces.select (h : HasKPSectorWordTraces hν t dg F f a d)
    (hT : t.RealizesCut dg π T) (ht : IsTraceClass T)
    (hp : HasKPTestProduct ((q).comp D.coverMap) t.full F)
    (i : I) (L : W → Submodule ℂ H → Prop)
    (hu : ∀ w : W, IsKPSectorSelector hν ε Ω w.val (F (.inl w.val)) (f w)
      (kpLinearParameters r V i.val w) (L w))
    {B : Set (Submodule ℂ H)} {R : Submodule ℂ H → Prop} (hB : B = {X ∈ C | R X})
    (hR : ∀ X ∈ C, kpDiscreteTraceWeight C T X ≠ 0 → (∀ w, L w X) → R X) :
    HasSum (fun j : B => if ∀ w, L w j.val then d * kpDiscreteTraceWeight C T j.val else 0)
      (a i) := by
  unfold IsKPSectorSelector at hu
  choose u hu he using hu
  let p := fun (X : Submodule ℂ H) (w : W) => u w X
  have hs := h.fiber hOpen hπ hA hC hε hw hσ hT ht hp p hu i
  obtain ⟨hb,_⟩ := hT.sectorWeights (Nat.succ_ne_zero _) hOpen hπ hA hC hε hw ht hp
  refine kpSectorSum_restrict (w := fun X => if ∀ w, L w X then d * kpDiscreteTraceWeight C T X else 0)
    hB ?_ ?_
  · refine sum_indicator (b := fun j : C => d * kpDiscreteTraceWeight C T j.val) hs ?_
    intro j hn
    refine Iff.trans ?_ (kpTraceSatakeFamily.fiber_iff (fun j : C => p j.val) i j).symm
    rw [funext_iff]
    apply forall_congr'
    intro w
    obtain ⟨hx,hz⟩ := hC.1 j.val j.property
    apply he w j.val hx hz
    obtain ⟨hm,hi,_,hz',_⟩ := (hu w).1 j.val hx []
    obtain ⟨_,_,_,_,_,_,μ,_,_⟩ := hz'
    exact hb.liftedSupport (Nat.succ_ne_zero _) hOpen hπ hA hσ j (right_ne_zero_of_mul hn)
      (.inl w.val) hm μ hi
  · intro X hX hn
    split
    · rename_i hl
      rw [show kpDiscreteTraceWeight C T X = 0 from Classical.byContradiction fun hne => hn (hR X hX hne hl), mul_zero]
    · rfl

end Langlands.KazhdanPatterson

namespace Langlands.KazhdanPatterson.KPTraceCoverData

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain Langlands.Automorphic
open KTheory GlobalClassFieldTheory.Reciprocity Langlands.Correspondence Langlands.Unramified
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
open NormalizedTwoCocycle.Extension (inl)

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r + 1) c)

section Local

variable (v : HeightOneSpectrum (𝓞 K))
  (hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n)

local notation "G" => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "D" => C.tameSplit v hv

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)

variable (S : CuspidalOperatorRealization K r) (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
/-- Tame standard words detect the local lift to the specified cuspidal
component whenever its parameter is realized by a spherical target. -/
theorem tameSelector :
    letI := C.topology
    letI := C.group
    letI := (D).topology
    letI : MeasurableSpace G := borel _
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (μ : Measure G) [μ.IsHaarMeasure] (ϖ : Fvˣ),
    IsUniformizingElement (ValuativeRel.valuation Fv) ϖ → HasKPStandardGenerators Fv r ϖ →
    ∀ u, C.HasTameTarget v hv e S Ω μ ϖ u →
    ∀ b : (C.datum.localCocycle (.inl v)).Extension → ℂ,
      (∀ k ∈ C.datum.liftedLevel (.inl v), ∀ x, b (k * x) = b x) →
    IsKPSectorSelector hν C.ε.val Ω v b (fun l => C.tameWordFactor v hv μ ϖ l b) u
      (IsKPFinitePlaceGlobalLift hζ v c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property e ν hν S) := by
  let := C.topology
  have := C.group
  let := (D).topology
  let : MeasurableSpace G := borel _
  intro ν hν hfin μ hμ ϖ hϖ hgen u hu b hb
  exact ⟨C.tameParameter v hv hν μ ϖ, C.tameWordSystem v hv hν μ ϖ b hb,
    fun X hx hz hs => C.globalLift_iff_tameTarget v hv e S Ω hν μ ϖ hϖ hgen X hx hz hs u hu⟩

end Local
end Langlands.KazhdanPatterson.KPTraceCoverData
