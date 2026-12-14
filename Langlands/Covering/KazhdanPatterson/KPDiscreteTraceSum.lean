import Langlands.Covering.KazhdanPatterson.KPAdelicDiscreteSpectrum
import Langlands.Representation.Unitary.DiscretePartHilbertSum
import Langlands.Analysis.HilbertSumTraceProof
import Langlands.Analysis.OperatorTraceProof

/-! # Absolute trace sums on the genuine discrete spectrum -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.Analysis Langlands.Analysis.OperatorIdeals
open NormalizedTwoCocycle.Extension (inl)

attribute [local instance] trivialCoefficientAction

set_option maxHeartbeats 1400000 in
private theorem packet_trace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {B : Set (Submodule ℂ E)} (hb : ∀ X ∈ B, IsClosed (X : Set E))
    (ho : B.Pairwise (fun X Y => X ⟂ Y)) (T : E →L[ℂ] E) (hT : IsTraceClass T)
    (hr : ∀ x, T x ∈ (sSup B).topologicalClosure) :
    letI : ∀ X : B, CompleteSpace X.val := fun X => (hb X.val X.property).completeSpace_coe
    HasSum (fun X : B => operatorTrace
      (X.val.orthogonalProjectionOnto ∘L T ∘L X.val.subtypeL)) (operatorTrace T) := by
  let S := (sSup B).topologicalClosure
  have : CompleteSpace S := (sSup B).isClosed_topologicalClosure.completeSpace_coe
  let W : Option B → Submodule ℂ E := fun i => i.elim Sᗮ Subtype.val
  have : ∀ i, CompleteSpace (W i) := by
    rintro (_ | X)
    · exact S.isClosed_orthogonal.completeSpace_coe
    · exact (hb X.val X.property).completeSpace_coe
  have hle (X : B) : X.val ≤ S := (le_sSup X.property).trans (sSup B).le_topologicalClosure
  have hW : IsHilbertSum ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ) := by
    refine IsHilbertSum.mkInternal _ (orthogonalFamily_iff_pairwise.mpr ?_) ?_
    · rintro (_ | X) (_ | Y) h
      · exact (h rfl).elim
      · exact Submodule.isOrtho_iff_le.mpr (Submodule.orthogonal_le (hle Y))
      · exact Submodule.isOrtho_iff_le.mpr ((hle X).trans S.le_orthogonal_orthogonal)
      · exact ho X.property Y.property (fun e => h (congrArg some (Subtype.ext e)))
    · rw [← S.sup_orthogonal_of_hasOrthogonalProjection]
      apply sup_le
      · exact Submodule.topologicalClosure_mono (sSup_le fun X hX => le_iSup W (some ⟨X, hX⟩))
      · exact (le_iSup W none).trans (Submodule.le_topologicalClosure _)
  have hs := (hilbertSum_trace_hasSum W hW T hT).2
  let f := fun i => operatorTrace ((W i).orthogonalProjectionOnto ∘L T ∘L (W i).subtypeL)
  have hz : ∀ i, i ∉ Set.range (@some B) → f i = 0 := by
    rintro (_ | X) h
    · have h0 : (W none).orthogonalProjectionOnto ∘L T ∘L (W none).subtypeL = 0 := by
        ext1 x
        change (W none).orthogonalProjectionOnto (T x) = 0
        rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
        exact S.le_orthogonal_orthogonal (hr x)
      unfold f
      rw [h0, operatorTrace_zero]
    · exact (h ⟨X, rfl⟩).elim
  exact (Option.some_injective B).hasSum_iff hz |>.mpr hs

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
  {ε : A →* ℂˣ}

local notation "H" => Lp ℂ 2 ν
local notation "π" => kpL2RightAction ν hν

private theorem genuine_closed : IsClosed (kpGenuineL2 ν hν ε : Set H) := by
  change IsClosed {x : H | ∀ a : A, kpL2RightTranslate ν hν (inl D.cocycle a) x = (ε a : ℂ) • x}
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun a => isClosed_eq (kpL2RightTranslate ν hν _).continuous
    (continuous_id.const_smul (ε a : ℂ))

/-- The projection of a genuine vector onto any irreducible summand is zero
unless that summand is itself genuine. -/
theorem kpGenuineL2.projection_zero {X : Submodule ℂ H} [CompleteSpace X]
    (hX : IsIrreducibleSubrepresentation π X) (hn : ¬ IsKPDiscreteAutomorphicRepresentation ν hν ε X)
    {x : H} (hx : x ∈ kpGenuineL2 ν hν ε) : X.orthogonalProjectionOnto x = 0 := by
  let Z := kpGenuineL2 ν hν ε
  have hz : X ⊓ Z = ⊥ := by
    refine (hX.2.2.2 (X ⊓ Z) inf_le_left (hX.1.inter genuine_closed) ?_).resolve_right
      (fun he => hn ⟨inf_eq_left.mp he, hX⟩)
    intro g y hy
    refine ⟨hX.2.2.1 g y hy.1, fun a => ?_⟩
    have he := Subgroup.mem_center_iff.mp (D.cocycle.inl_mem_center a) g
    change π (inl D.cocycle a) (π g y) = (ε a : ℂ) • π g y
    rw [← Module.End.mul_apply, ← map_mul, ← he, map_mul, Module.End.mul_apply,
      hy.2 a, map_smul]
  have hp : X.starProjection x ∈ X ⊓ Z := by
    refine ⟨X.starProjection_apply_mem _, fun a => ?_⟩
    rw [← starProjection_map_comm π (fun g z => (kpL2RightTranslate ν hν g).norm_map z)
      hX.2.2.1, hx a, map_smul]
  rw [hz] at hp
  exact Subtype.ext hp

set_option Elab.async false

open scoped Classical

set_option maxHeartbeats 1300000

/-- The diagonal trace at a summand of the chosen decomposition, extended by
zero to all subspaces of the automorphic Hilbert space. -/
def kpDiscreteTraceWeight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (S : Set (Submodule ℂ E)) (T : E →L[ℂ] E) (X : Submodule ℂ E) : ℂ :=
  if h : X ∈ S ∧ IsClosed (X : Set E) then
    have : CompleteSpace X := h.2.completeSpace_coe
    operatorTrace (X.orthogonalProjectionOnto ∘L T ∘L X.subtypeL)
  else 0

theorem kpDiscreteTraceWeight_eq {B : Set (Submodule ℂ (Lp ℂ 2 ν))}
    (hB : ∀ X ∈ B, IsIrreducibleSubrepresentation π X)
    (T : H →L[ℂ] H) {X : Submodule ℂ H} [CompleteSpace X] (h : X ∈ B) :
    kpDiscreteTraceWeight B T X = operatorTrace (X.orthogonalProjectionOnto ∘L T ∘L X.subtypeL) :=
  dite_eq_left (And.intro h (hB X h).1)

/-- A genuine range forces the trace support into the genuine summands. -/
theorem kpDiscreteTraceWeight_support {B : Set (Submodule ℂ (Lp ℂ 2 ν))}
    (hB : ∀ X ∈ B, IsIrreducibleSubrepresentation π X)
    {T : H →L[ℂ] H} (hg : ∀ x, T x ∈ kpGenuineL2 ν hν ε) {X : Submodule ℂ H}
    (hn : kpDiscreteTraceWeight B T X ≠ 0) : X ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν ε X := by
  have hx : X ∈ B := by
    by_contra h
    exact hn (dite_eq_right (fun hh => h hh.1))
  have : CompleteSpace X := (hB X hx).1.completeSpace_coe
  refine ⟨hx, ?_⟩
  by_contra h
  have h0 : X.orthogonalProjectionOnto ∘L T ∘L X.subtypeL = 0 := by
    ext1 x
    exact kpGenuineL2.projection_zero (hB X hx) h (hg x)
  apply hn
  rw [kpDiscreteTraceWeight_eq hB T hx, h0, operatorTrace_zero]

/-- Absolute trace expansion on the discrete part, for an arbitrary orthogonal
irreducible decomposition and with no requirement of multiplicity one. -/
theorem hasSum_kpDiscreteTraceWeight {B : Set (Submodule ℂ (Lp ℂ 2 ν))}
    (hB : ∀ X ∈ B, IsIrreducibleSubrepresentation π X)
    (ho : B.Pairwise (fun X Y => X ⟂ Y)) (hd : (sSup B).topologicalClosure = discretePart π)
    {T : H →L[ℂ] H} (hT : IsTraceClass T) (hr : ∀ x, T x ∈ discretePart π) :
    HasSum (kpDiscreteTraceWeight B T) (operatorTrace T) := by
  have hz : ∀ X, X ∉ Set.range (@Subtype.val _ (· ∈ B)) → kpDiscreteTraceWeight B T X = 0 :=
    fun X hn => dite_eq_right (fun hx => hn ⟨⟨X, hx.1⟩, rfl⟩)
  refine (Subtype.val_injective.hasSum_iff hz).mp ?_
  rw [← hd] at hr
  have : ∀ X : B, CompleteSpace X.val := fun X => (hB X.val X.property).1.completeSpace_coe
  exact (packet_trace (fun X h => (hB X h).1) ho T hT hr).congr_fun fun X =>
    kpDiscreteTraceWeight_eq hB T X.property

end Langlands.KazhdanPatterson
