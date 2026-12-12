import Langlands.BaseChange.Unitary.SimilitudeSphericalSeparation
import Langlands.BaseChange.Unitary.SimilitudeTraceWeightsReduction

/-! # Traces of permutation-triangular operators

See `PrincipalSeriesPermutedTrace.md`.
-/

noncomputable section

set_option autoImplicit false

universe u

namespace Langlands.BaseChange.Unitary

section PermutedTriangular

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type*} [Field K] {V : Type*}
  [AddCommGroup V] [Module K V] (b : Module.Basis ι K V) (stage : ι → ℕ)

/-- The span of the basis vectors of strictly smaller stage. -/
def earlierSpan (i : ι) : Submodule K V :=
  Submodule.span K (b '' {j | stage j < stage i})

omit [Fintype ι] [DecidableEq ι] in
theorem repr_self_eq_zero_of_mem_earlierSpan {i : ι} {x : V} (hx : x ∈ earlierSpan b stage i) :
    b.repr x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    have hji : j ≠ i := fun h => (lt_irrefl (stage i)) (h ▸ hj)
    rw [Module.Basis.repr_self, Finsupp.single_eq_of_ne hji.symm]
  | zero => simp
  | add x y _ _ hx hy => simp [hx, hy]
  | smul a x _ hx => simp [hx]

omit [Fintype ι] [DecidableEq ι] in
theorem earlierSpan_mono {i j : ι} (h : stage j ≤ stage i) :
    earlierSpan b stage j ≤ earlierSpan b stage i := by
  apply Submodule.span_mono
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨k, lt_of_lt_of_le hk h, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
/-- An operator moving each basis vector to a basis vector of the same stage modulo earlier
stages preserves the earlier spans. -/
theorem mapsTo_earlierSpan (s : ι → ι) (hs : ∀ i, stage (s i) = stage i) (J : Module.End K V)
    (hJ : ∀ i, J (b i) - b (s i) ∈ earlierSpan b stage i) (i : ι) :
    ∀ x ∈ earlierSpan b stage i, J x ∈ earlierSpan b stage i := by
  intro x hx
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j, hj, rfl⟩ := hy
    have hj' : stage j ≤ stage i := le_of_lt hj
    have h1 : b (s j) ∈ earlierSpan b stage i :=
      Submodule.subset_span ⟨s j, show stage (s j) < stage i by rw [hs]; exact hj, rfl⟩
    have h2 := earlierSpan_mono b stage hj' (hJ j)
    have h3 := (earlierSpan b stage i).add_mem h2 h1
    rwa [sub_add_cancel] at h3
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- The trace of `J ∘ T`, where `J` permutes a graded basis along `s` and `T` is triangular with
diagonal `c`, is the sum of `c` over the fixed labels of `s`. -/
theorem trace_comp_eq_sum_fixed (s : ι → ι) (hs : ∀ i, stage (s i) = stage i)
    (J T : Module.End K V) (c : ι → K)
    (hJ : ∀ i, J (b i) - b (s i) ∈ earlierSpan b stage i)
    (hT : ∀ i, T (b i) - c i • b i ∈ earlierSpan b stage i) :
    LinearMap.trace K V (J ∘ₗ T) = ∑ i ∈ Finset.univ.filter (fun i => s i = i), c i := by
  rw [LinearMap.trace_eq_matrix_trace K b, Matrix.trace, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply, LinearMap.comp_apply]
  have hTi : T (b i) = c i • b i + (T (b i) - c i • b i) := by abel
  have hJi : J (b i) = b (s i) + (J (b i) - b (s i)) := by abel
  have h1 := repr_self_eq_zero_of_mem_earlierSpan b stage (hJ i)
  have h2 := repr_self_eq_zero_of_mem_earlierSpan b stage
    (mapsTo_earlierSpan b stage s hs J hJ i _ (hT i))
  rw [hTi, map_add, map_smul, hJi]
  simp only [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, h1, h2,
    Module.Basis.repr_self, smul_eq_mul, add_zero]
  by_cases hsi : s i = i
  · rw [hsi]
    simp
  · simp [hsi, Finsupp.single_eq_of_ne (Ne.symm hsi)]

end PermutedTriangular

namespace PrincipalSeries.CyclicBorelAction

open Langlands.Group.RelativeWeyl

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] {B : BorelData G} (σ : CyclicBorelAction B)

open Classical in
/-- On a permuted Jacquet grading, the trace of the Jacquet action of the generator followed by
a torus element is the sum of the normalized characters of the fixed labels. -/
theorem HasPermutedJacquetGrading.exists_trace {χ : B.UnramifiedCharacter}
    {V : SmoothRep.{0, u, u} ℂ G} {A : σ.Intertwiner V} {labels : Finset B.W}
    (hgr : σ.HasPermutedJacquetGrading χ A labels) :
    ∃ (J : Module.End ℂ (B.jacquet V)) (h : ∀ w ∈ labels, σ.weyl w ∈ labels),
      σ.IsJacquetAction A J ∧ ∀ t : B.borel.M,
        LinearMap.trace ℂ (B.jacquet V) ((B.jacquet V).ρ t ∘ₗ J) =
          ∑ w ∈ Finset.univ.filter (fun w : ↥labels =>
              (⟨σ.weyl w.val, h w.val w.property⟩ : ↥labels) = w),
            (((B.borel.halfModulus * χ.weylCharacter w.val) t : ℂˣ) : ℂ) := by
  classical
  obtain ⟨h, J, b, stage, hJ, hw⟩ := hgr
  refine ⟨J, h, hJ, fun t => ?_⟩
  have := Module.Finite.of_basis b
  have := Module.Free.of_basis b
  rw [LinearMap.trace_comp_comm']
  exact trace_comp_eq_sum_fixed b stage (fun w => ⟨σ.weyl w.val, h w.val w.property⟩)
    (fun w => (hw w).1) J ((B.jacquet V).ρ t)
    (fun w => (((B.borel.halfModulus * χ.weylCharacter w.val) t : ℂˣ) : ℂ))
    (fun w => (hw w).2.2) (fun w => (hw w).2.1 t)

end PrincipalSeries.CyclicBorelAction

namespace PrincipalSeries.CyclicBorelAction

open Langlands.Group.RelativeWeyl

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] {B : BorelData G} (σ : CyclicBorelAction B)

/-- On a Jacquet module with Weyl-labelled weights, the twisted elementary Jacquet operator on
the vectors fixed by the compact part of the torus has the trace of the induced action of the
intertwiner followed by the torus element on the whole Jacquet module. -/
theorem trace_twistedElementaryJacquetAction_eq
    (hnorm : ∀ (w : B.W) (k : B.borel.M), (k : G) ∈ B.level.subgroup →
      ((torusAction B.borel.M w k : B.borel.M) : G) ∈ B.level.subgroup)
    {χ : B.UnramifiedCharacter} {V : SmoothRep.{0, u, u} ℂ G} {S : Finset B.W}
    (h : B.HasWeylWeights χ V S) (A : σ.Intertwiner V) (J : Module.End ℂ (B.jacquet V))
    (hJ : σ.IsJacquetAction A J)
    (hσN : ∀ g, σ.automorphism g ∈ B.borel.U ↔ g ∈ B.borel.U)
    (hσM : ∀ g, σ.automorphism g ∈ B.borel.M ↔ g ∈ B.borel.M)
    (hσK : ∀ g, σ.automorphism g ∈ B.level.subgroup ↔ g ∈ B.level.subgroup)
    (t : Subgroup.center B.borel.M) :
    LinearMap.trace ℂ _ (Jacquet.twistedElementaryJacquetAction V.representation B.borel.U
        B.borel.M B.borel.normalizes B.level.subgroup A.equiv hσN hσM hσK t) =
      LinearMap.trace ℂ _ ((B.jacquet V).ρ t.val ∘ₗ J) := by
  let E := Jacquet.Localization.trivialEquiv V.representation B.borel.U B.borel.M
    B.borel.normalizes
  let L := Jacquet.Localization.action V.representation B.borel.U 1 B.borel.M
    B.borel.normalizes (Jacquet.Localization.isInvariant_one B.borel.U B.borel.M
      B.borel.normalizes)
  have hconj (m : B.borel.M) :
      Jacquet.action V.representation B.borel.U B.borel.M B.borel.normalizes m =
        E.toLinearEquiv.conj (L m) := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨y, rfl⟩ := E.toLinearEquiv.surjective x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    exact (LinearMap.congr_fun (E.isIntertwining' m) y).symm
  let J' : Module.End ℂ (Jacquet.Localization.Coinvariants V.representation B.borel.U 1) := J
  have htwist : Jacquet.coinvariantTwist V.representation B.borel.U A.equiv hσN =
      E.toLinearEquiv.conj J' := by
    refine LinearMap.ext fun x => ?_
    obtain ⟨v, rfl⟩ := Jacquet.mk_surjective V.representation B.borel.U x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe]
    have hq : E.toLinearEquiv.symm (Jacquet.mk V.representation B.borel.U v) =
        Jacquet.Localization.mk V.representation B.borel.U 1 v :=
      E.toLinearEquiv.symm_apply_eq.mpr rfl
    rw [hq]
    have hJv := hJ v
    change J' (Jacquet.Localization.mk V.representation B.borel.U 1 v) =
      Jacquet.Localization.mk V.representation B.borel.U 1 (A.equiv v) at hJv
    rw [hJv]
    rfl
  have htop : fixedVectors (Jacquet.action V.representation B.borel.U B.borel.M
      B.borel.normalizes) (B.level.subgroup.comap B.borel.M.subtype) = ⊤ := by
    rw [eq_top_iff]
    intro x _ k
    change Jacquet.action V.representation B.borel.U B.borel.M B.borel.normalizes k.val x = x
    have h1 : L k.val = 1 := B.jacquet_apply_eq_one_of_hasWeylWeights hnorm h k.val k.property
    rw [hconj]
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, h1, Module.End.one_apply,
      LinearEquiv.coe_coe]
    exact E.toLinearEquiv.apply_symm_apply x
  rw [← LinearMap.trace_conj' _ (LinearEquiv.ofTop _ htop)]
  have hop : (LinearEquiv.ofTop _ htop).conj (Jacquet.twistedElementaryJacquetAction
      V.representation B.borel.U B.borel.M B.borel.normalizes B.level.subgroup A.equiv hσN hσM
      hσK t) = Jacquet.action V.representation B.borel.U B.borel.M B.borel.normalizes t.val *
        Jacquet.coinvariantTwist V.representation B.borel.U A.equiv hσN := by
    refine LinearMap.ext fun x => ?_
    rfl
  rw [hop, hconj, htwist, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp,
    LinearMap.trace_conj']
  rfl

end PrincipalSeries.CyclicBorelAction

end Langlands.BaseChange.Unitary
