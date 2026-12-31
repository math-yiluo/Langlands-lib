import Langlands.Covering.KazhdanPatterson.KPLeviOutsideLevel
import Langlands.Covering.KazhdanPatterson.KPLeviProjectedTrace
import Langlands.Covering.KazhdanPatterson.KPIntertwinedWordTrace

/-! # Hecke words on the fixed space of a dense induced realization -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 150000
namespace Langlands.KazhdanPatterson.KPTraceCoverData.AdelicUnitaryAction
open Global NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open Langlands.Analysis.OperatorIdeals Langlands.Automorphic Langlands.Unramified
open KPSphericalCuspidalFamily TraceFormula.RestrictedTensor
open private uniformLetters_realize from Langlands.Covering.KazhdanPatterson.KPLeviAdelicTrace
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} {r : ℕ}
  {C : KPTraceCoverData hζ (r+1) c} {V : Finset (Global.FinitePlace K)}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (π : C.AdelicUnitaryAction H) (hV : C.IsUniformOutside V) (D : C.LeviSectionFamily)
local notation "Good" => {v // v ∉ V}
local notation "Letter" => Good × Fin (r+2) × Bool
local notation "U" => C.outsideLift V
local notation "R" => π.action.comp (U).subtype
local notation "z" => fun v : Good => D.parameter v.val

/-- The Hilbert action has a dense equivariant realization of sections smooth
for the finite adelic cover, with the normalized parabolic law outside `V`. -/
def HasDenseSections : Prop :=
  ∃ P : KPSectionRealization π.action D.space, DenseRange P.realize ∧
    (letI := C.topology
     letI := C.datum.adelicTopology
     IsSmooth (P.action.comp (kpFiniteAdelicCover C.datum).subtype)) ∧
    ∀ v : Good, P.Covariant (C.twistedEmbedding v.val) (C.tameSplit v.val (hV v).1)
      (kpFinitePlace_natCast_ne_zero (n := n) v.val) D.shape (D.action v.val)

variable [CompleteSpace H] {π hV D}
  (hd : π.HasDenseSections hV D) (h1 : KPMezoAssumptionOne n (r+1) c) (hr : 1 < r+1)
include hd h1 hr

/-- The fixed projection, even on vectors outside the algebraic realization,
has simultaneous Hecke eigenvalues given by the inducing family. -/
theorem HasDenseSections.project (w : Letter) (y : H) :
    π.uniformLetters hV w (fixedProjection R y) = heckeLetters z w • fixedProjection R y := by
  obtain ⟨P,hp,hs,hc⟩ := hd
  let L := fixedProjection R
  have he : (fun x => π.uniformLetters hV w (L x)) = (fun x => heckeLetters z w • L x) := by
    apply hp.equalizer ((π.uniformLetters hV w).continuous.comp L.continuous)
      (continuous_const.smul L.continuous)
    funext x
    have hf := C.finite_orbit_outsideLift V hV P.action x (hs x)
    obtain ⟨a,ha,he⟩ := P.project U π.isometry x hf
    change π.uniformLetters hV w (fixedProjection R (P.realize x)) =
      heckeLetters z w • fixedProjection R (P.realize x)
    rw [← he]
    refine uniformLetters_realize π hV D P h1 hr a ?_ w
    intro v b hb
    exact P.fixedSection U (C.twistedEmbedding v.val) (C.tameSplit v.val (hV v).1)
      (kpFinitePlace_natCast_ne_zero (n := n) v.val) D.shape (D.action v.val)
      (C.twistedEmbedding_mem_outsideLift V hV v) (hc v) ha b hb
  exact congrFun he y

theorem HasDenseSections.fixed (w : Letter) {y : H} (hy : y ∈ fixedSubspace R) :
    π.uniformLetters hV w y = heckeLetters z w • y := by
  have he := hd.project h1 hr w y
  rwa [fixedProjection_eq_self R hy] at he

variable (A B : H →L[ℂ] H) (hA : ∀ x, A x ∈ fixedSubspace (π.action.comp (C.outsideLift V).subtype))
include hA

/-- Scalar formula with the word inserted before the bounded map. Only the
composition without the word needs to be trace class. -/
theorem HasDenseSections.intertwined (ht : IsTraceClass (B ∘L A)) (l : List Letter) :
    kpIntertwinedWordTrace A B (π.uniformLetters hV) l =
      operatorTrace (B ∘L A) * (l.map (heckeLetters z)).prod :=
  kpIntertwinedWordTrace_eq A B _ ht _ (fun w x => hd.fixed h1 hr w (hA x)) l

/-- Cyclically moving the bounded map to the input gives a proper Levi word
trace on the original space. The bounded map need not preserve the fixed space. -/
theorem HasDenseSections.leviTerm [CompactSpace (AdeleQuotient K)]
    (hD : D.IsDiscreteProper)
    (e : ∀ v : Global.FinitePlace K, FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
    (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm) (ht : IsTraceClass A) :
    KPLeviTraceTerm (KPGenuineBlockSystem hζ c) V r
      (kpIntertwinedWordTrace A B (π.uniformLetters hV)) := by
  let Y := π.uniformLetters hV
  have heq : kpIntertwinedWordTrace A B Y = kpLeviWordTrace ((1 : H →L[ℂ] H) ∘L (A ∘L B)) Y := by
    funext l
    exact (operatorTrace_comp_comm B ((l.map Y).prod ∘L A)
      (operatorTrace_comp_comm (l.map Y).prod A ht).1).2.2
  rw [heq]
  refine KPLeviTraceTerm.of_heckeGenerators Y ?_ 1 (A ∘L B)
    (operatorTrace_comp_comm B A ht).2.1 (Set.range A) ?_ ?_
  · exact fun v i => π.letter_adjoint v.val (hV v).1 (kpFiniteUniformizer v.val) i
  · intro x
    exact (Submodule.span ℂ (Set.range A)).le_topologicalClosure
      (Submodule.subset_span (Set.mem_range_self (f := A) (B x)))
  · rintro _ ⟨x,rfl⟩
    exact ⟨z, hD.leviParameter V h1 e he,fun w => hd.fixed h1 hr w (hA x)⟩

end Langlands.KazhdanPatterson.KPTraceCoverData.AdelicUnitaryAction
