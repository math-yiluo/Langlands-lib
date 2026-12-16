import Langlands.Covering.KazhdanPatterson.KPGenuineTransferredComparison
import Langlands.TraceFormula.RestrictedTensor.LocalTrace
import Langlands.Analysis.HilbertSumTraceProof

/-! # Hecke words on orthogonal sums for proper Levi terms -/
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson

open Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.RestrictedTensor
open Langlands.Global Langlands.Automorphic Langlands.Unramified Langlands.Correspondence
open KPSphericalCuspidalFamily

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  {ι : Type*} (S : ι → Submodule ℂ E) [∀ i, CompleteSpace (S i)] (T : E →L[ℂ] E)

/-- Diagonal compression of a test with intertwiner, evaluated by the trace. -/
def kpLeviWeight (i : ι) : ℂ :=
  operatorTrace ((S i).orthogonalProjectionOnto ∘L T ∘L (S i).subtypeL)

omit [CompleteSpace E] in
theorem kpLeviWeight_support {i : ι} (hi : kpLeviWeight S T i ≠ 0) :
    ∃ x ∈ S i, (S i).starProjection (T x) ≠ 0 := by
  by_contra! hn
  have hz : (S i).orthogonalProjectionOnto ∘L T ∘L (S i).subtypeL = 0 := by
    ext1 x
    apply Subtype.ext
    exact hn x x.property
  exact hi (by rw [kpLeviWeight, hz, operatorTrace_zero])

/-- The Hilbert trace sum also applies when only the range of the test
lies in the closed span. The summands need not be invariant under `T`. -/
theorem hasSum_kpLeviWeight (ho : Pairwise fun i j => S i ⟂ S j)
    (hT : IsTraceClass T) (hr : ∀ x, T x ∈ (⨆ i, S i).topologicalClosure) :
    HasSum (kpLeviWeight S T) (operatorTrace T) := by
  let A := (⨆ i, S i).topologicalClosure
  have : CompleteSpace A := (⨆ i, S i).isClosed_topologicalClosure.completeSpace_coe
  let W : Option ι → Submodule ℂ E := fun i => i.elim Aᗮ S
  have : ∀ i, CompleteSpace (W i) := by
    rintro (_ | i)
    · exact A.isClosed_orthogonal.completeSpace_coe
    · exact (inferInstance : CompleteSpace (S i))
  have hle (i : ι) : S i ≤ A := (le_iSup S i).trans (Submodule.le_topologicalClosure _)
  have hW : IsHilbertSum ℂ (fun i => W i) (fun i => (W i).subtypeₗᵢ) := by
    refine IsHilbertSum.mkInternal _ (orthogonalFamily_iff_pairwise.mpr ?_) ?_
    · rintro (_ | i) (_ | j) h
      · exact (h rfl).elim
      · exact Submodule.isOrtho_iff_le.mpr (Submodule.orthogonal_le (hle j))
      · exact Submodule.isOrtho_iff_le.mpr ((hle i).trans A.le_orthogonal_orthogonal)
      · exact ho (fun e => h (congrArg some e))
    · rw [← A.sup_orthogonal_of_hasOrthogonalProjection]
      exact sup_le (Submodule.topologicalClosure_mono (iSup_le fun i => le_iSup W (some i)))
        ((le_iSup W none).trans (Submodule.le_topologicalClosure _))
  have hz : ∀ i, i ∉ Set.range (@some ι) → kpLeviWeight W T i = 0 := by
    rintro (_ | i) h
    · have h0 : (W none).orthogonalProjectionOnto ∘L T ∘L (W none).subtypeL = 0 := by
        ext1 x
        change (W none).orthogonalProjectionOnto (T x) = 0
        rw [Submodule.orthogonalProjectionOnto_eq_zero_iff]
        exact A.le_orthogonal_orthogonal (hr x)
      rw [kpLeviWeight, h0, operatorTrace_zero]
    · exact (h ⟨i, rfl⟩).elim
  exact ((Option.some_injective ι).hasSum_iff hz).mpr (hilbertSum_trace_hasSum W hW T hT).2

variable {D : Type*} (Y : D → E →L[ℂ] E)

/-- Trace of a word of spherical operators against a fixed test, which
may already include a global intertwining operator. -/
def kpLeviWordTrace (l : List D) : ℂ := operatorTrace ((l.map Y).prod ∘L T)

theorem hasSum_kpLeviWeight_mul_word (ho : Pairwise fun i j => S i ⟂ S j)
    (hT : IsTraceClass T) (hr : ∀ x, T x ∈ (⨆ i, S i).topologicalClosure)
    (z : ι → D → ℂ) (hz : ∀ i w, ∀ x ∈ S i, Y w x = z i w • x) (l : List D) :
    HasSum (fun i => kpLeviWeight S T i * (l.map (z i)).prod) (kpLeviWordTrace T Y l) := by
  obtain ⟨hleft,ht,he⟩ := operatorTrace_comp_comm (l.map Y).prod T hT
  rw [kpLeviWordTrace, he]
  refine (hasSum_kpLeviWeight S _ ho ht (fun x => hr _)).congr_fun ?_
  intro i
  have hprod (x : S i) : (l.map Y).prod x = (l.map (z i)).prod • (x : E) := by
    clear ht he hleft
    induction l with
    | nil => simp
    | cons w l ih =>
      simp only [List.map_cons, List.prod_cons]
      change Y w ((l.map Y).prod x) = _
      rw [ih, map_smul, hz i w x x.property, smul_smul, mul_comm]
  have hc : (S i).orthogonalProjectionOnto ∘L (T ∘L (l.map Y).prod) ∘L (S i).subtypeL =
      (l.map (z i)).prod • ((S i).orthogonalProjectionOnto ∘L T ∘L (S i).subtypeL) := by
    ext1 x
    change (S i).orthogonalProjectionOnto (T ((l.map Y).prod x)) = _
    rw [hprod, map_smul, map_smul]
    rfl
  simp only [kpLeviWeight, hc, operatorTrace_smul _ _ (isTraceClass_compression (S i) T hT), mul_comm]

section Expansion

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {r : ℕ} {V : Finset (Global.FinitePlace K)}
local notation "W" => {v // v ∉ V}
local notation "Letter" => W × Fin (r+2) × Bool

/-- The expansion and bounds follow from a trace-class test and the
spherical action. Only summands with nonzero diagonal compression
require the block description. -/
theorem kpLeviWordTrace_expansion {J : Type} (M : J → Submodule ℂ E) [∀ i, CompleteSpace (M i)]
    (ho : Pairwise fun i j => M i ⟂ M j) (hT : IsTraceClass T)
    (hr : ∀ x, T x ∈ (⨆ i, M i).topologicalClosure) (A : Letter → E →L[ℂ] E)
    (z : J → W → Eigenvalues (r+1))
    (hz : ∀ i w, ∀ x ∈ M i, A w x = heckeLetters (z i) w • x)
    {R : ∀ (s : ℕ) (U : Finset (Global.FinitePlace K)), ({v // v ∉ U} → Eigenvalues (s+1)) → Prop}
    (hp : ∀ i, (∃ x ∈ M i, (M i).starProjection (T x) ≠ 0) →
      (∃ k, k ≠ 1 ∧ ∃ a : Fin k → PositiveRankCuspidalClass K, KPIsobaricBlockProduct (V := V) a (z i)) ∨
      ∃ (k : ℕ) (m : Fin k → ℕ) (U : Fin k → Finset (Global.FinitePlace K))
        (p : ∀ j, {v // v ∉ U j} → Eigenvalues (m j + 1)),
        (∀ j, R (m j) (U j) (p j)) ∧ KPLowerBlockProduct (V := V) (z i) m U p) :
    KPBlockWordExpansion R V r (kpLeviWordTrace T A) := by
  refine ⟨J, kpLeviWeight M T, z, ?_, hasSum_kpLeviWeight_mul_word M T A ho hT hr _ hz,
    fun i hi => hp i (kpLeviWeight_support M T hi)⟩
  intro w j
  refine ⟨‖A (w,j,false)‖, ?_⟩
  intro i hi
  obtain ⟨x,hx,hne⟩ := kpLeviWeight_support M T hi
  have hx0 : x ≠ 0 := by rintro rfl; simp at hne
  have h := (A (w,j,false)).le_opNorm x
  rw [hz i _ x hx, norm_smul] at h
  exact le_of_mul_le_mul_right h (norm_pos_iff.mpr hx0)

end Expansion
end Langlands.KazhdanPatterson
