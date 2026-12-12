import Langlands.Representation.RealReductive.CompactEnvelopingNilradicalDetectionStatement
import Langlands.Algebra.ComplementaryPBWFiltrationProof
import Langlands.Algebra.EnvelopingPBWEvaluation
import Langlands.Representation.RealReductive.IwasawaTraceCovectors
import Langlands.Algebra.UniversalEnvelopingFilteredMaps
import Langlands.Algebra.FilteredSymmetricAlgebraSymmetrization
import Langlands.Representation.RealReductive.LanglandsClassification.MinimalPositiveChamberConjugation

/-! # Detection by compact translates of nilradical coinvariants -/

open scoped TensorProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.CompactEnvelopingInduction

open Langlands.Algebra Langlands.Algebra.UniversalEnveloping
open Langlands.Archimedean.HarishChandraPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  (P : ParabolicPair R) (hP : P.IsMinimal) (E : ModuleRep.{v, u, w} R.compactPair)

local notation "U" => UniversalEnvelopingAlgebra ℂ
local notation "L" => R.complexLieAlgebra
local notation "Q" => P.complexSplitNilradical
local notation "N" => P.iwasawaNilradical
local notation "A" => P.iwasawaSplit

private theorem inclusion_word {M : Type*} [LieRing M] [LieAlgebra ℂ M]
    (B : LieSubalgebra ℂ M) (l : List B) :
    LieEnvelopingEquiv.map B.incl (word ℂ B l) = word ℂ M (l.map Subtype.val) :=
  map_word ℂ B (LieEnvelopingEquiv.map B.incl) B.incl.toLinearMap
    (LieEnvelopingEquiv.map_generator B.incl) l

private theorem iwasawaCoordinates_tensor_degree_evaluation {r s : ℕ}
    (bL : Module.Basis (Fin r) ℂ L) (bQ : Module.Basis (Fin s) ℂ Q)
    {d : ℕ} (f : L →ₗ[ℂ] ℂ) (hf : ∀ k : R.kAlgebra, f k = 0)
    {a : U L} (ha : a ∈ degreeFiltration ℂ L d) (e : E.Space) :
    iwasawaCoordinates P hP E (tensor E a e) ∈ tensorDegreeFiltration ℂ Q E.Space d ∧
      pbwTensorEvaluation bQ d (f.comp P.complexSplitNilradical.incl.toLinearMap)
        (iwasawaCoordinates P hP E (tensor E a e)) = pbwEvaluation bL d f a • e := by
  let T : U L →ₗ[ℂ] U Q ⊗[ℂ] E.Space :=
    (iwasawaCoordinates P hP E).toLinearMap.comp
      ((InducedAlgebraModule.relations (compactInclusion R) (coefficientAction E)).mkQ.comp
        ((TensorProduct.mk ℂ (U L) E.Space).flip e))
  change T a ∈ tensorDegreeFiltration ℂ Q E.Space d ∧
    pbwTensorEvaluation bQ d (f.comp P.complexSplitNilradical.incl.toLinearMap) (T a) =
      pbwEvaluation bL d f a • e
  have hs := (complementaryPBWFiltration L Q R.kAlgebra (P.complexSplitNilradical_isCompl hP) d).le ha
  clear ha
  induction hs using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨q, k, hqk, rfl⟩ := hz
    have hq : q.length ≤ d := by omega
    have hcoord :
        T (word ℂ L (q.map Subtype.val) * word ℂ L (k.map Subtype.val)) =
          word ℂ Q q ⊗ₜ[ℂ] coefficientAction E (word ℂ R.kAlgebra k) e := by
      change iwasawaCoordinates P hP E (tensor E _ e) = _
      rw [← inclusion_word Q, ← inclusion_word R.kAlgebra]
      exact iwasawaCoordinates_tensor_mul P hP E (word ℂ Q q) (word ℂ R.kAlgebra k) e
    rw [hcoord]
    refine ⟨tmul_mem_tensorDegreeFiltration
      (degreeFiltration_mono ℂ Q hq (word_mem_degreeFiltration ℂ Q q)) _, ?_⟩
    rw [pbwTensorEvaluation_tmul, pbwEvaluation_word bQ d _ q hq]
    have happ :
        word ℂ L (q.map Subtype.val) * word ℂ L (k.map Subtype.val) =
          word ℂ L ((q.map Subtype.val) ++ (k.map Subtype.val)) := by
      simp [word]
    rw [happ, pbwEvaluation_word bL d _ _ (by simpa using hqk)]
    cases k with
    | nil => simp [Function.comp_def]
    | cons x k =>
      have hq' : q.length ≠ d := by simp at hqk; omega
      simp [hq', hf x]
  | zero => simp
  | add a₁ a₂ _ _ ih₁ ih₂ =>
    exact ⟨by simpa only [map_add] using Submodule.add_mem _ ih₁.1 ih₂.1,
      by rw [map_add, map_add, map_add, ih₁.2, ih₂.2, add_smul]⟩
  | smul c a _ ih =>
    exact ⟨by simpa only [map_smul] using Submodule.smul_mem _ c ih.1,
      by rw [map_smul, map_smul, map_smul, ih.2, smul_assoc]⟩

private theorem nilradicalProjection_degree_evaluation {r s : ℕ}
    (bQ : Module.Basis (Fin r) ℂ Q) (bA : Module.Basis (Fin s) ℂ A)
    {d : ℕ} (f : Q →ₗ[ℂ] ℂ) (hf : ∀ n : N, f n = 0)
    {z : U Q ⊗[ℂ] E.Space} (hz : z ∈ tensorDegreeFiltration ℂ Q E.Space d) :
    nilradicalProjection P hP E ((iwasawaCoordinates P hP E).symm z) ∈
        tensorDegreeFiltration ℂ A E.Space d ∧
      pbwTensorEvaluation bA d (f.comp P.iwasawaSplit.incl.toLinearMap)
        (nilradicalProjection P hP E ((iwasawaCoordinates P hP E).symm z)) =
        pbwTensorEvaluation bQ d f z := by
  let g := f.comp P.iwasawaSplit.incl.toLinearMap
  let T := (nilradicalProjection P hP E).comp (iwasawaCoordinates P hP E).symm.toLinearMap
  change T z ∈ tensorDegreeFiltration ℂ A E.Space d ∧
    pbwTensorEvaluation bA d g (T z) = pbwTensorEvaluation bQ d f z
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, e, ha, rfl⟩ := hz
    let t := (TensorProduct.mk ℂ (U Q) E.Space).flip e
    change T (t a) ∈ tensorDegreeFiltration ℂ A E.Space d ∧
      pbwTensorEvaluation bA d g (T (t a)) = pbwTensorEvaluation bQ d f (t a)
    have hs := (complementaryPBWFiltration Q N A P.iwasawaNilradical_isCompl d).le ha
    clear ha
    induction hs using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨n, b, hnb, rfl⟩ := ha
      have hb : b.length ≤ d := by omega
      have hproj :
          T (t (word ℂ Q (n.map Subtype.val) * word ℂ Q (b.map Subtype.val))) =
            iwasawaNilradicalAugmentation P (word ℂ N n) • (word ℂ A b ⊗ₜ[ℂ] e) := by
        change nilradicalProjection P hP E
          ((iwasawaCoordinates P hP E).symm (_ ⊗ₜ[ℂ] e)) = _
        rw [iwasawaCoordinates_symm_tmul, ← inclusion_word N, ← inclusion_word A]
        exact nilradicalProjection_tensor_mul P hP E (word ℂ N n) (word ℂ A b) e
      rw [hproj]
      refine ⟨Submodule.smul_mem _ _ (tmul_mem_tensorDegreeFiltration
        (degreeFiltration_mono ℂ A hb (word_mem_degreeFiltration ℂ A b)) e), ?_⟩
      rw [map_smul, pbwTensorEvaluation_tmul, pbwEvaluation_word bA d _ b hb]
      change _ = pbwTensorEvaluation bQ d f
        ((word ℂ Q (n.map Subtype.val) * word ℂ Q (b.map Subtype.val)) ⊗ₜ[ℂ] e)
      have happ :
          word ℂ Q (n.map Subtype.val) * word ℂ Q (b.map Subtype.val) =
            word ℂ Q ((n.map Subtype.val) ++ (b.map Subtype.val)) := by
        simp [word]
      rw [pbwTensorEvaluation_tmul, happ, pbwEvaluation_word bQ d _ _ (by simpa using hnb)]
      cases n with
      | nil => simp [g, Function.comp_def]
      | cons x n =>
        simp only [word_cons, map_mul, iwasawaNilradicalAugmentation_generator, zero_mul,
          zero_smul]
        simp [hf x]
    | zero => simp
    | add a₁ a₂ _ _ ih₁ ih₂ =>
      refine ⟨?_, by simp only [map_add, ih₁.2, ih₂.2]⟩
      simpa only [map_add] using Submodule.add_mem _ ih₁.1 ih₂.1
    | smul c a _ ih =>
      refine ⟨?_, by simp only [map_smul, ih.2]⟩
      simpa only [map_smul] using Submodule.smul_mem _ c ih.1
  | zero => simp
  | add z₁ z₂ _ _ ih₁ ih₂ =>
    refine ⟨?_, by simp only [map_add, ih₁.2, ih₂.2]⟩
    simpa only [map_add] using Submodule.add_mem _ ih₁.1 ih₂.1
  | smul c z _ ih =>
    refine ⟨?_, by simp only [map_smul, ih.2]⟩
    simpa only [map_smul] using Submodule.smul_mem _ c ih.1

/-- In split coordinates the nilradical projection preserves the PBW filtration.
Evaluation of its degree `d` symbol agrees with evaluation before projection
at any covector that annihilates both discarded Lie subalgebras. -/
theorem nilradicalProjection_tensor_degree_evaluation {r s : ℕ}
    (bL : Module.Basis (Fin r) ℂ L) (bA : Module.Basis (Fin s) ℂ A)
    {d : ℕ} (f : L →ₗ[ℂ] ℂ) (hk : ∀ k : R.kAlgebra, f k = 0)
    (hn : ∀ n : N, f n.val.val = 0)
    {a : U L} (ha : a ∈ degreeFiltration ℂ L d) (e : E.Space) :
    nilradicalProjection P hP E (tensor E a e) ∈ tensorDegreeFiltration ℂ A E.Space d ∧
      pbwTensorEvaluation bA d
        ((f.comp P.complexSplitNilradical.incl.toLinearMap).comp P.iwasawaSplit.incl.toLinearMap)
        (nilradicalProjection P hP E (tensor E a e)) = pbwEvaluation bL d f a • e := by
  let bQ := Module.finBasis ℂ Q
  obtain ⟨hdegree, heval⟩ := iwasawaCoordinates_tensor_degree_evaluation P hP E bL bQ f hk ha e
  obtain ⟨hdegree', heval'⟩ := nilradicalProjection_degree_evaluation P hP E bQ bA
    (f.comp P.complexSplitNilradical.incl.toLinearMap) hn hdegree
  simpa only [LinearEquiv.symm_apply_apply, heval] using And.intro hdegree' heval'

private theorem adjoint_pbwEvaluation {r : ℕ} (b : Module.Basis (Fin r) ℂ L)
    (k : R.maximalCompact) (Y : R.lieAlgebra) {d : ℕ} {a : U L}
    (ha : a ∈ degreeFiltration ℂ L d) :
    pbwEvaluation b d (R.complexTraceCovector (R.maximalCompactAdjoint k Y))
      (R.envelopingAdjoint (k : G) a) = pbwEvaluation b d (R.complexTraceCovector Y) a := by
  have hgen (x : L) : (R.envelopingAdjoint (k : G)).toAlgHom (UniversalEnvelopingAlgebra.ι ℂ x) =
      UniversalEnvelopingAlgebra.ι ℂ (R.pairAdjoint k x) :=
    R.envelopingAdjoint_ι (k : G) x
  have hs := (degreeFiltration_eq_envelopingWordSpan ℂ L d).le ha
  clear ha
  induction hs using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨l, hl, rfl⟩ := ha
    have hword : R.envelopingAdjoint (k : G) (word ℂ L l) =
        word ℂ L (l.map (R.pairAdjoint k)) :=
      map_word ℂ L (R.envelopingAdjoint (k : G)).toAlgHom (R.pairAdjoint k) hgen l
    rw [hword, pbwEvaluation_word b d _ _ (by simpa using hl), pbwEvaluation_word b d _ l hl]
    simp [Function.comp_def, R.complexTraceCovector_pairAdjoint]
  | zero => simp
  | add a₁ a₂ _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | smul c a _ ih => simp only [map_smul, ih]

private theorem groupAction_degree_evaluation {r s : ℕ}
    (bL : Module.Basis (Fin r) ℂ L) (bQ : Module.Basis (Fin s) ℂ Q)
    (k : R.maximalCompact) (Y : R.lieAlgebra) (hY : Y ∈ R.pSpace)
    (hAdY : R.maximalCompactAdjoint k Y ∈ R.pSpace) {d : ℕ}
    {z : U Q ⊗[ℂ] E.Space} (hz : z ∈ tensorDegreeFiltration ℂ Q E.Space d) :
    let z' := iwasawaCoordinates P hP E (groupAction E k ((iwasawaCoordinates P hP E).symm z))
    z' ∈ tensorDegreeFiltration ℂ Q E.Space d ∧
      pbwTensorEvaluation bQ d ((R.complexTraceCovector (R.maximalCompactAdjoint k Y)).comp
        P.complexSplitNilradical.toSubmodule.subtype) z' =
      E.groupAction k
        (pbwTensorEvaluation bQ d ((R.complexTraceCovector Y).comp
          P.complexSplitNilradical.toSubmodule.subtype) z) := by
  let C := (iwasawaCoordinates P hP E).toLinearMap.comp
    ((groupAction E k).comp (iwasawaCoordinates P hP E).symm.toLinearMap)
  let f := R.complexTraceCovector Y
  let f' := R.complexTraceCovector (R.maximalCompactAdjoint k Y)
  let j := P.complexSplitNilradical.incl.toLinearMap
  change C z ∈ tensorDegreeFiltration ℂ Q E.Space d ∧
    pbwTensorEvaluation bQ d (f'.comp j) (C z) =
      E.groupAction k (pbwTensorEvaluation bQ d (f.comp j) z)
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨a, e, ha, rfl⟩ := hz
    let i := LieEnvelopingEquiv.map P.complexSplitNilradical.incl
    have hi : i a ∈ degreeFiltration ℂ L d :=
      algHom_mem_degreeFiltration ℂ Q L i (fun x => by
        rw [LieEnvelopingEquiv.map_generator]
        exact generator_mem_degreeOne ℂ L _) ha
    have hki : R.envelopingAdjoint (k : G) (i a) ∈ degreeFiltration ℂ L d :=
      algHom_mem_degreeFiltration ℂ L L (R.envelopingAdjoint (k : G)).toAlgHom (fun x => by
        change R.envelopingAdjoint (k : G) (UniversalEnvelopingAlgebra.ι ℂ x) ∈ _
        rw [R.envelopingAdjoint_ι]
        exact generator_mem_degreeOne ℂ L _) hi
    have h := (iwasawaCoordinates_tensor_degree_evaluation P hP E bL bQ f
      (R.complexTraceCovector_kAlgebra hY) hi e).2
    have h' := iwasawaCoordinates_tensor_degree_evaluation P hP E bL bQ f'
      (R.complexTraceCovector_kAlgebra hAdY) hki (E.groupAction k e)
    have hC : C (a ⊗ₜ[ℂ] e) =
        iwasawaCoordinates P hP E
          (tensor E (R.envelopingAdjoint (k : G) (i a)) (E.groupAction k e)) := by
      simp [C, i]
    rw [hC]
    refine ⟨h'.1, ?_⟩
    rw [← iwasawaCoordinates_symm_tmul P hP E a e, LinearEquiv.apply_symm_apply] at h
    change _ = E.groupAction k (pbwTensorEvaluation bQ d (f.comp j) (a ⊗ₜ[ℂ] e))
    rw [h'.2, adjoint_pbwEvaluation bL k Y hi, h, map_smul]
  | zero => simp
  | add z₁ z₂ _ _ ih₁ ih₂ =>
    exact ⟨by simpa only [map_add] using Submodule.add_mem _ ih₁.1 ih₂.1,
      by simp only [map_add, ih₁.2, ih₂.2]⟩
  | smul c z _ ih =>
    exact ⟨by simpa only [map_smul] using Submodule.smul_mem _ c ih.1,
      by simp only [map_smul, ih.2]⟩

end Langlands.RealReductive.CompactEnvelopingInduction

namespace Langlands.RealReductive

open Langlands.Algebra.UniversalEnveloping CompactEnvelopingInduction

universe u v w

/-- Every nonzero vector in compact enveloping induction has a compact translate
with nonzero image in the nilradical coinvariants. -/
theorem compactEnvelopingNilradicalDetection :
    CompactEnvelopingNilradicalDetectionStatement.{u, v, w} := by
  intro 𝔸 _ _ _ _ _ G _ _ _ R P hP E x hx
  let bL := Module.finBasis ℂ R.complexLieAlgebra
  let bA := Module.finBasis ℂ P.iwasawaSplit
  obtain ⟨s, bQ, hcov⟩ := P.exists_iwasawaBasis_traceCovectors hP
  let z := iwasawaCoordinates P hP E x
  have heval (d : ℕ) (hz : z ∈ tensorDegreeFiltration ℂ P.complexSplitNilradical E.Space d)
      (t : Fin s → ℝ) : pbwTensorEvaluation bQ d (bQ.constr ℂ (fun i => (t i : ℂ))) z = 0 := by
    obtain ⟨Y, hY, hYt⟩ := hcov t
    obtain ⟨k, H, hk, _⟩ := minimalPositiveChamberConjugation P hP Y (R.mem_pSpace.mp hY)
    let H' : R.lieAlgebra := ⟨(H : 𝔸), P.splitPart_le H.property⟩
    have hH : R.maximalCompactAdjoint k Y = H' := by
      apply Subtype.ext
      rw [R.coe_maximalCompactAdjoint, ← R.ad_apply]
      exact hk
    have hpH : H' ∈ R.pSpace := R.mem_pSpace.mpr (P.dagger_eq H H.property)
    have hAdY : R.maximalCompactAdjoint k Y ∈ R.pSpace := by
      rw [hH]
      exact hpH
    have htransport := groupAction_degree_evaluation P hP E bL bQ k Y hY hAdY hz
    simp only [z, LinearEquiv.symm_apply_apply] at htransport
    rw [hH] at htransport
    let f := (R.complexTraceCovector H').comp P.complexSplitNilradical.toSubmodule.subtype
    have hf (n : P.iwasawaNilradical) : f (n : P.complexSplitNilradical) = 0 :=
      P.complexTraceCovector_nilradical H ⟨n.val.val, n.property⟩
    have hs := (nilradicalProjection_degree_evaluation P hP E bQ bA f hf htransport.1).2
    rw [LinearEquiv.symm_apply_apply, hx k, map_zero] at hs
    apply (E.groupAction.apply_bijective k).injective
    rw [← hYt, ← htransport.2, ← hs, map_zero]
  obtain ⟨d, hd⟩ := exists_mem_tensorDegreeFiltration z
  apply (iwasawaCoordinates P hP E).injective
  rw [map_zero]
  change z = 0
  induction d with
  | zero => exact eq_zero_of_mem_tensorDegreeFiltration_zero bQ hd (heval 0 hd)
  | succ d ih =>
    exact ih (mem_tensorDegreeFiltration_of_evaluation bQ hd (heval (d + 1) hd))

end Langlands.RealReductive
