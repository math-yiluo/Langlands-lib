import Langlands.Covering.KazhdanPatterson.KPTraceEquivariantTensor
import Langlands.Covering.KazhdanPatterson.KPTraceRemovalDistribution

/-! # Varying the auxiliary test in the two adelic tensors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6500
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global KTheory NumberField IsDedekindDomain Filter
open HarmonicAnalysis HarmonicAnalysis.Distribution kpTraceCentreCoordinates
open GeneralLinear GlobalClassFieldTheory.Reciprocity Automorphic
open NormalizedTwoCocycle.Extension (inl)
open scoped NNReal Classical KPTracePlace
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

namespace KPTraceCoverData
variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  {v : Global.FinitePlace K} (d : C.Component v)
set_option quotPrecheck false
local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear (r+1) (KTheory.placeCompletion K w)
local notation "D" => C.datum
local notation "B" => fun w => NormalizedTwoCocycle.Extension ((D).localCocycle w)
local notation "A" => C.tracePlace d
local notation "Q" => kpNumberFieldAdelicLinearHomeomorph (K := K) n (r+1)
local notation "j" => WeilHilbertSymbol.kpTraceTwistedEquiv hζ c C.hc C.ρ C.hJ C.s C.hs v

/-- The linear tensor factors with an arbitrary rescaled test at the chosen place. -/
def varyLinear (a : ℝ≥0) (f : ∀ w : V, (L) w → ℂ) (g : SchwartzBruhat (A).Lin) :=
  Function.update f (.inl v) (C.selectedLinear d a (g,0))

/-- The cover tensor factors with an arbitrary projected and rescaled test at the chosen place. -/
def varyCover (e : ℝ≥0) (u : ∀ w : V, B w → ℂ) (k : SchwartzBruhat (A).E) :=
  Function.update u (.inl v) (C.selectedCover d e (0,k))

theorem varyCover_projected (e : ℝ≥0) (u : ∀ w : V, B w → ℂ) (k : SchwartzBruhat (A).E) :
    C.varyCover d e u (antiGenuineProjection (inl (A).G) (A).ε.val k) = C.varyCover d e u k := by
  let J := antiGenuineProjection (inl (A).G) (A).ε.val
  have he : J (J k) = J k := antiGenuineProjection_eq_self _ _
    (isAntiGenuine_antiGenuineProjection _ _ k)
  unfold varyCover
  congr 1
  change (e : ℂ) • ((J (J k) : (A).E → ℂ) ∘ j) = (e : ℂ) • ((J k : (A).E → ℂ) ∘ j)
  rw [he]

private theorem cover_local (e : ℝ≥0) :
    letI := C.topology
    KPTraceEquivariantFamily (fun k : SchwartzBruhat (A).E => C.selectedCover d e (0,k)) := by
  let := C.topology
  have hi : (inl (A).G).range ≤ Subgroup.center (A).E := by
    rintro _ ⟨a,rfl⟩
    exact (A).G.inl_mem_center a
  exact @KPTraceEquivariantFamily.projected (A).E _ (A).D.topology (A).D.isTopologicalGroup
    _ _ _ (A).roots _ (C.topology (.inl v)) j (C.isHomeomorph_twisted v d.D)
    (e : ℂ) (inl (A).G) (A).ε.val hi

theorem varyFactors (a e : ℝ≥0) {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}
    (g : SchwartzBruhat (A).Lin) (k : SchwartzBruhat (A).E) :
    letI := C.topology
    kpTraceTensorFactors D C.ε.val f u →
    kpTraceTensorFactors D C.ε.val (C.varyLinear d a f g) (C.varyCover d e u k) := by
  let := C.topology
  rintro ⟨hc,hk,ho,hg,hu,hv,hs⟩
  have hl := (KPTraceEquivariantFamily.scale (X := (A).Lin) (a : ℂ)).2.2.1 g
  have ht := (C.cover_local d e).2.2.1 k
  unfold varyLinear varyCover
  refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_,?_⟩
  · intro w
    by_cases h : w = .inl v
    · subst w; erw [Function.update_self]; exact hl.1
    erw [Function.update_of_ne h]; exact hc w
  · intro w
    by_cases h : w = .inl v
    · subst w; erw [Function.update_self]; exact hl.2
    erw [Function.update_of_ne h]; exact hk w
  · filter_upwards [ho, eventually_cofinite_ne (Sum.inl v : V)] with w hw hn
    erw [Function.update_of_ne hn]; exact hw
  · intro w
    by_cases h : w = .inl v
    · subst w
      erw [Function.update_self]
      exact @kpTraceSelectedFactor_genuine K _ _ n r _ hζ c C v d.D.topology d.D.isTopologicalGroup (A).roots e k
    erw [Function.update_of_ne h]; exact hg.genuine w
  · filter_upwards [hg.eventually_eq_one, eventually_cofinite_ne (Sum.inl v : V)] with w hw hn
    erw [Function.update_of_ne hn]; exact hw
  · intro w
    by_cases h : w = .inl v
    · subst w; erw [Function.update_self]; exact ht.1
    erw [Function.update_of_ne h]; exact hu w
  · intro w
    by_cases h : w = .inl v
    · subst w; erw [Function.update_self]; exact ht.2
    erw [Function.update_of_ne h]; exact hv w
  · filter_upwards [hs, eventually_cofinite_ne (Sum.inl v : V)] with w hw hn
    erw [Function.update_of_ne hn]; exact hw

/-- Both unaveraged tensors intertwine auxiliary conjugation and are linear
in the test at the selected place. -/
def AuxiliaryFamilyStatement : Prop :=
  letI := C.topology
  letI := C.group
  letI := (D).adelicTopology
  ∀ {v : Global.FinitePlace K} (d : C.Component v) (a e : ℝ≥0)
    {f : ∀ w : V, (L) w → ℂ} {u : ∀ w : V, B w → ℂ}, kpTraceTensorFactors D C.ε.val f u →
    KPTraceEquivariantFamily (fun g => linearTensor Q (C.varyLinear d a f g)) ∧
    KPTraceEquivariantFamily (fun k => (D).restrictedTensor (C.varyCover d e u k))

theorem auxiliaryFamily : C.AuxiliaryFamilyStatement := by
  let := C.topology
  let := C.group
  let := (D).adelicTopology
  intro v d a e f u h
  constructor
  · exact kpTraceEquivariantTensor (Q).toMonoidHom (Q).surjective (.inl v) f
      (fun g => C.selectedLinear d a (g,0)) _ (KPTraceEquivariantFamily.scale (X := (C.tracePlace d).Lin) (a : ℂ))
      (fun g => (C.varyFactors d a e g 0 h).restrictedLinear D)
  · exact kpTraceEquivariantTensor (D).coverMap (D).coverMap_surjective (.inl v) u
      (fun k => C.selectedCover d e (0,k)) _ (C.cover_local d e)
      (fun k => (C.varyFactors d a e 0 k h).restrictedCover D C.levels C.proj)

end KPTraceCoverData
end Langlands.KazhdanPatterson
