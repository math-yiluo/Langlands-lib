import Langlands.BaseChange.CyclicInductionSupercuspidalEllipticTestStatement
import Langlands.BaseChange.CyclicInductionEllipticity
import Langlands.BaseChange.CyclicInductionRegularDensity
import Langlands.BaseChange.EllipticLocusClopen
import Langlands.BaseChange.CharacterFunction
import Langlands.BaseChange.TwistedVanDijk.Measures
import Langlands.Representation.Character.TransportProof

/-!
# Support sets for elliptic test functions of cyclic automorphic induction

Auxiliary results for `CyclicInductionSupercuspidalEllipticTestStatement`:

* `isProjectivelyStronglyRegular_of_trace_ne_zero`: a regular semisimple element with nonzero
  trace has strongly regular image in `PGL_n`;
* `ellipticTestLocus b m`: the elements of `GL_m(E)` with regular elliptic image in `GL_{md}(F)`
  and nonzero traces, with its properties (`properties_of_mem_ellipticTestLocus`), Galois
  stability (`entrywiseAut_mem_ellipticTestLocus`), openness (`isOpen_ellipticTestLocus`) and
  density near the regular elliptic elements (`exists_mem_ellipticTestLocus`);
* `IsCharacterFunction.comp_entrywiseAut`: character functions of Galois conjugates of a
  representation.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Langlands.JacquetLanglands Filter MeasureTheory HarmonicAnalysis
open scoped _root_.Topology

universe u v uW

section ProjectiveRegularity

variable {K : Type u} [Field K] {n : ℕ}

/-- A regular semisimple element of `GL_n(K)` with nonzero trace has strongly regular image in
`PGL_n`: taking traces in `x g x⁻¹ = z g` gives `tr g = z tr g`. -/
theorem isProjectivelyStronglyRegular_of_trace_ne_zero {g : GeneralLinear n K}
    (hg : IsRegularSemisimple g) (htr : Matrix.trace (g : Matrix (Fin n) (Fin n) K) ≠ 0) :
    IsProjectivelyStronglyRegular g := by
  refine ⟨hg, fun z x hx => ?_⟩
  set f := algebraMap K (AlgebraicClosure K)
  have h := congrArg (fun y : GeneralLinear n (AlgebraicClosure K) =>
    Matrix.trace (y : Matrix (Fin n) (Fin n) (AlgebraicClosure K))) hx
  simp only [Units.val_mul] at h
  rw [Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul,
    Matrix.trace_smul, smul_eq_mul] at h
  have ht : Matrix.trace ((Matrix.GeneralLinearGroup.map f g : GeneralLinear n (AlgebraicClosure K)) :
      Matrix (Fin n) (Fin n) (AlgebraicClosure K)) = f (Matrix.trace (g : Matrix (Fin n) (Fin n) K)) := by
    simp [Matrix.trace, map_sum]
  have hne : f (Matrix.trace (g : Matrix (Fin n) (Fin n) K)) ≠ 0 :=
    (map_ne_zero f).2 htr
  rw [ht] at h
  apply Units.ext
  simpa using (mul_eq_right₀ hne).1 h.symm

/-- The trace of an element of `GL_n(K)` depends continuously on the element. -/
theorem continuous_trace_val (K : Type*) [Field K] [TopologicalSpace K] [IsTopologicalRing K]
    (n : ℕ) : Continuous fun g : GeneralLinear n K => Matrix.trace (g : Matrix (Fin n) (Fin n) K) := by
  have hval : Continuous (fun γ : GeneralLinear n K => γ.val) := Units.continuous_val
  unfold Matrix.trace
  apply continuous_finsetSum
  intro i _
  have hentry : Continuous (fun A : Matrix (Fin n) (Fin n) K => A i i) :=
    (continuous_apply i).comp (continuous_apply i)
  exact hentry.comp hval

end ProjectiveRegularity

section LocusAlgebra

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E] {d m : ℕ}

/-- The elements `h` of `GL_m(E)` whose image in `GL_{md}(F)` under the embedding defined by
`b` is regular elliptic, and such that the traces of `h` and of its image are nonzero. -/
def ellipticTestLocus (b : Module.Basis (Fin d) F E) (m : ℕ) : Set (GeneralLinear m E) :=
  {h | IsRegularElliptic (restrictionEmbedding b m h) ∧
    Matrix.trace (h : Matrix (Fin m) (Fin m) E) ≠ 0 ∧
    Matrix.trace (restrictionEmbedding b m h : Matrix (Fin (m * d)) (Fin (m * d)) F) ≠ 0}

/-- An element of `ellipticTestLocus b m` is regular elliptic with strongly regular image in
`PGL_m`, and its image in `GL_{md}(F)` is regular elliptic with strongly regular image in
`PGL_{md}`. -/
theorem properties_of_mem_ellipticTestLocus {σ : E ≃ₐ[F] E} (hσ : IsCyclicAlgebra σ d)
    (b : Module.Basis (Fin d) F E) {h : GeneralLinear m E} (hh : h ∈ ellipticTestLocus b m) :
    IsRegularElliptic h ∧ IsProjectivelyStronglyRegular h ∧
      IsRegularElliptic (restrictionEmbedding b m h) ∧
      IsProjectivelyStronglyRegular (restrictionEmbedding b m h) := by
  obtain ⟨hι, htrE, htrF⟩ := hh
  have hreg : IsRegularSemisimple (restrictionEmbedding b m h) := hι.1
  have hell : IsRegularElliptic h := (isRegularElliptic_restrictionEmbedding_iff hσ b hreg).1 hι
  exact ⟨hell, isProjectivelyStronglyRegular_of_trace_ne_zero hell.1 htrE, hι,
    isProjectivelyStronglyRegular_of_trace_ne_zero hreg htrF⟩

/-- The set `ellipticTestLocus b m` is stable under the entrywise action of every
automorphism of `E/F`. -/
theorem entrywiseAut_mem_ellipticTestLocus (b : Module.Basis (Fin d) F E) (τ : E ≃ₐ[F] E)
    {h : GeneralLinear m E} (hh : h ∈ ellipticTestLocus b m) :
    entrywiseAut τ m h ∈ ellipticTestLocus b m := by
  obtain ⟨hι, htrE, htrF⟩ := hh
  set U := restrictionGaloisUnit b τ m
  refine ⟨?_, ?_, ?_⟩
  · rw [restrictionEmbedding_entrywiseAut]
    have h' := Langlands.BaseChange.isRegularElliptic_conj_iff U⁻¹ (restrictionEmbedding b m h)
    rw [inv_inv] at h'
    exact h'.2 hι
  · have ht : Matrix.trace (entrywiseAut τ m h : Matrix (Fin m) (Fin m) E) =
        τ (Matrix.trace (h : Matrix (Fin m) (Fin m) E)) := by
      simp only [Matrix.trace, Matrix.diag, map_sum]
      rfl
    rw [ht]
    exact (map_ne_zero τ).2 htrE
  · rw [restrictionEmbedding_entrywiseAut, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm,
      ← mul_assoc, Units.inv_mul, one_mul]
    exact htrF

end LocusAlgebra

section LocusTopology

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
variable {d m : ℕ}

/-- The set `ellipticTestLocus b m` is open in `GL_m(E)`. -/
theorem isOpen_ellipticTestLocus (b : Module.Basis (Fin d) F E) (m : ℕ) :
    IsOpen (ellipticTestLocus b m) := by
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.t2Space E
  have hι := (isClosedEmbedding_restrictionEmbedding (m := m) b).continuous
  have htrE := continuous_trace_val E m
  have htrF := continuous_trace_val F (m * d)
  refine ((isOpen_regularElliptic F (m * d)).preimage hι).inter
    ((isOpen_ne_fun htrE continuous_const).inter
      (isOpen_ne_fun (htrF.comp hι) continuous_const))

omit [CharZero F] in
/-- Near `0` in a nonarchimedean local field, the points other than `0` avoid any given finite
set. -/
theorem eventually_nhdsNE_zero_notMem_of_finite {Z : Set F} (hZ : Z.Finite) :
    ∀ᶠ s in 𝓝[≠] (0 : F), s ∉ Z := by
  have := LocalFieldTopology.t2Space F
  have hZ0 : (Z \ {0})ᶜ ∈ 𝓝 (0 : F) := hZ.sdiff.isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [nhdsWithin_le_nhds hZ0, self_mem_nhdsWithin] with s h1 h2 hs
  exact h1 ⟨hs, h2⟩

/-- Every neighbourhood of a regular elliptic element of `GL_m(E)` meets
`ellipticTestLocus b m`. Inside the neighbourhood there is a regular elliptic `h₀` whose image
is regular semisimple, hence regular elliptic (Henniart–Herb, §8.12); moving along
`s ↦ h₀ + s · 1` (`s ∈ F` small and nonzero) keeps the image regular elliptic and avoids the at
most one parameter at which the trace of `h₀ + s · 1`, respectively of its image, vanishes. -/
theorem exists_mem_ellipticTestLocus [FiniteDimensional F E] {σ : E ≃ₐ[F] E}
    (hσ : IsCyclicAlgebra σ d) (b : Module.Basis (Fin d) F E) (hm : 0 < m)
    {g : GeneralLinear m E} (hg : IsRegularElliptic g) {N : Set (GeneralLinear m E)}
    (hN : N ∈ 𝓝 g) : ∃ h ∈ N, h ∈ ellipticTestLocus b m := by
  classical
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.t2Space E
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap F E).injective
  obtain ⟨h₀, hh₀N, hh₀ell, hh₀reg⟩ :=
    exists_mem_regularElliptic_restrictionRegular hσ b hm hg (interior_mem_nhds.2 hN)
  have hι₀ : IsRegularElliptic (restrictionEmbedding b m h₀) :=
    (isRegularElliptic_restrictionEmbedding_iff hσ b hh₀reg).2 hh₀ell
  have hN' : N ∩ {h | IsRegularElliptic (restrictionEmbedding b m h)} ∈ 𝓝 h₀ :=
    Filter.inter_mem (mem_interior_iff_mem_nhds.1 hh₀N)
      (((isOpen_regularElliptic F (m * d)).preimage
        (isClosedEmbedding_restrictionEmbedding b).continuous).mem_nhds hι₀)
  obtain ⟨A, hA, hAN⟩ : ∃ A ∈ 𝓝 (h₀ : Matrix (Fin m) (Fin m) E),
      Units.val ⁻¹' A ⊆ N ∩ {h | IsRegularElliptic (restrictionEmbedding b m h)} := by
    rw [(isEmbedding_generalLinear_val m).isInducing.nhds_eq_comap] at hN'
    exact Filter.mem_comap.1 hN'
  let p : F → Matrix (Fin m) (Fin m) E := fun s =>
    (h₀ : Matrix (Fin m) (Fin m) E) + Matrix.diagonal (fun _ => s • (1 : E))
  have hp : Continuous p :=
    continuous_const.add (continuous_id.smul continuous_const).matrix_diagonal
  have hp0 : p 0 = h₀ := by simp [p]
  have hpalg (s : F) : p s = (h₀ : Matrix (Fin m) (Fin m) E) +
      algebraMap F (Matrix (Fin m) (Fin m) E) s := by
    simp only [p, Algebra.algebraMap_eq_smul_one]
    congr 1
    ext i j
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  have htrE (s : F) : Matrix.trace (p s) =
      Matrix.trace (h₀ : Matrix (Fin m) (Fin m) E) + (m : E) * (s • (1 : E)) := by
    simp [p, Matrix.trace_add, Matrix.trace_diagonal]
  have htrF (s : F) : Matrix.trace (restrictionMatrixAlgHom b m (p s)) =
      Matrix.trace (restrictionEmbedding b m h₀ : Matrix (Fin (m * d)) (Fin (m * d)) F) +
        ((m * d : ℕ) : F) * s := by
    rw [hpalg, map_add, AlgHom.commutes, Matrix.trace_add, restrictionEmbedding_val]
    simp [Matrix.algebraMap_eq_diagonal, Matrix.trace_diagonal]
  have hd : 0 < d := hσ.pos
  have hmE : (m : E) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  have hmdF : ((m * d : ℕ) : F) ≠ 0 := Nat.cast_ne_zero.2 (Nat.mul_pos hm hd).ne'
  have hZE : {s : F | Matrix.trace (p s) = 0}.Finite := by
    refine Set.Subsingleton.finite fun s hs s' hs' => ?_
    simp only [Set.mem_ofPred_eq, htrE] at hs hs'
    have h1 : s • (1 : E) = s' • (1 : E) :=
      mul_left_cancel₀ hmE (by linear_combination hs - hs')
    exact smul_left_injective F one_ne_zero h1
  have hZF : {s : F | Matrix.trace (restrictionMatrixAlgHom b m (p s)) = 0}.Finite := by
    refine Set.Subsingleton.finite fun s hs s' hs' => ?_
    simp only [Set.mem_ofPred_eq, htrF] at hs hs'
    exact mul_left_cancel₀ hmdF (by linear_combination hs - hs')
  have hev : ∀ᶠ s in 𝓝[≠] (0 : F), p s ∈ A ∧ (p s).det ≠ 0 ∧
      s ∉ {s : F | Matrix.trace (p s) = 0} ∧
      s ∉ {s : F | Matrix.trace (restrictionMatrixAlgHom b m (p s)) = 0} := by
    have hpA : ∀ᶠ s in 𝓝 (0 : F), p s ∈ A := hp.continuousAt.preimage_mem_nhds (hp0 ▸ hA)
    have hdet : ∀ᶠ s in 𝓝 (0 : F), (p s).det ≠ 0 := by
      have hc : ContinuousAt (fun s => (p s).det) 0 := (hp.matrix_det).continuousAt
      have h0 : (p 0).det ≠ 0 := by
        rw [hp0]
        exact ((Matrix.isUnit_iff_isUnit_det _).1 h₀.isUnit).ne_zero
      exact hc.eventually_ne h0
    filter_upwards [nhdsWithin_le_nhds hpA, nhdsWithin_le_nhds hdet,
      eventually_nhdsNE_zero_notMem_of_finite hZE,
      eventually_nhdsNE_zero_notMem_of_finite hZF] with s h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  have := Langlands.LocalField.nhdsNE_zero_neBot F
  obtain ⟨s, hsA, hsdet, hsE, hsF⟩ := hev.exists
  let h := Matrix.GeneralLinearGroup.mkOfDetNeZero (p s) hsdet
  have hhA := hAN (show (h : Matrix (Fin m) (Fin m) E) ∈ A from hsA)
  exact ⟨h, hhA.1, hhA.2, hsE, hsF⟩

end LocusTopology

section CharacterTransport

variable {F : Type u} [Field F] [TopologicalSpace F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E]
variable {m : ℕ} [T2Space (GeneralLinear m E)] [LocallyCompactSpace (GeneralLinear m E)]
  [TotallyDisconnectedSpace (GeneralLinear m E)]
variable {W : Type uW} [AddCommGroup W] [Module ℂ W]

/-- If `Θ` is a character function of `τ`, then `x ↦ Θ (s x)` is a character function of the
conjugate `τ ∘ s` of `τ` by the entrywise action of an automorphism `s` of `E/F`: the
entrywise action preserves Haar measure, so this is the change of variables `x ↦ s x`. -/
theorem IsCharacterFunction.comp_entrywiseAut {τ : Representation ℂ (GeneralLinear m E) W}
    {hτ : IsAdmissible τ} {Θ : GeneralLinear m E → ℂ} (hΘ : IsCharacterFunction τ hτ Θ)
    (s : E ≃ₐ[F] E) (hs : IsAdmissible (τ.comp (entrywiseAut s m).toMonoidHom)) :
    IsCharacterFunction (τ.comp (entrywiseAut s m).toMonoidHom) hs
      (fun x => Θ (entrywiseAut s m x)) := by
  let _ : MeasurableSpace (GeneralLinear m E) := borel _
  have _ : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  intro μ _
  let e := TwistedVanDijk.entrywiseContinuousAut s m
  have hmap : μ.map e = μ := TwistedVanDijk.map_entrywiseAut_eq s μ
  have hmp : MeasurePreserving e μ μ := ⟨e.continuous.measurable, hmap⟩
  obtain ⟨hloc, hdist⟩ := hΘ μ
  refine ⟨?_, fun f => ?_⟩
  · have h := (locallyIntegrable_map_homeomorph e.toHomeomorph (μ := μ) (f := Θ)).1
    exact h (by rw [show μ.map e.toHomeomorph = μ from hmap]; exact hloc)
  · have h := Character.distribution_comp_automorphism μ τ e hmp hτ hs f
    refine h.trans ?_
    rw [hdist, ← hmp.integral_comp e.toHomeomorph.measurableEmbedding]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    have hx : e.symm.toHomeomorph (e x) = x := e.symm_apply_apply x
    simp only [Hecke.TestFunction.pullback_apply, hx]
    rfl

end CharacterTransport

end Langlands.BaseChange
