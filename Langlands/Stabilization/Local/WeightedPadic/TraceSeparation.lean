import Langlands.BaseChange.TwistedCharacter.LinearIndependence
import Langlands.BaseChange.OpenSubgroupCliffordCharacter
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Separation of arbitrary endomorphisms by twisted traces -/

noncomputable section
open Classical MeasureTheory
open scoped DirectSum

namespace Langlands.Stabilization.Local.WeightedPadic
open HarmonicAnalysis BaseChange Hecke

universe g u v w

variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]

section Single
variable {V : Type v} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ G V) (hπ : IsAdmissible π)

/-- Trace distribution as a linear map of the inserted endomorphism. -/
def traceInsertion : Module.End ℂ V →ₗ[ℂ] Distribution G where
  toFun := twistedDistribution μ π hπ
  map_add' := twistedDistribution_add μ π hπ
  map_smul' := twistedDistribution_smul μ π hπ

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
/-- A corner element acts on the whole space by first averaging at its level. -/
private theorem corner_on_space (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (e : HeckeAlgebra.Corner μ K hK) (v : V) :
    heckeAction μ π hπ.1 (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK e) v =
      (cornerAction μ π hπ.1 K hK e (fixedProjection μ π hπ.1 K hK v)).val := by
  rw [cornerAction_apply, fixedProjection_apply, ← HeckeAlgebra.Corner.toHeckeAlgebra_one,
    ← Module.End.mul_apply, ← map_mul, ← map_mul, mul_one]

end Single

variable {ι : Type u} {V : ι → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (π : ∀ i, Representation ℂ G (V i)) (hπ : ∀ i, IsAdmissible (π i))
  (hirr : ∀ i, (π i).IsIrreducible)
  (hne : Pairwise fun i j => ¬ Nonempty ((π i).Equiv (π j)))

include hirr hne in
/-- A finite sum of insertions of nonzero endomorphisms in inequivalent
irreducible admissible representations is nonzero. The operators need not
preserve any common compact open level. -/
theorem sum_traceInsertion_ne_zero [Fintype ι] [Nonempty ι]
    (T : ∀ i, Module.End ℂ (V i)) (ht : ∀ i, T i ≠ 0) :
    ∑ i, traceInsertion μ (π i) (hπ i) (T i) ≠ 0 := by
  have hw : ∀ i, ∃ v : V i, T i v ≠ 0 := by
    intro i
    by_contra! h
    exact ht i (LinearMap.ext h)
  choose v hv using hw
  choose U hU using fun i => (hπ i).1 (v i)
  choose U' hU' using fun i => (hπ i).1 (T i (v i))
  obtain ⟨K, hKU, hK, -⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G ∅
    (Finset.univ.inf fun i => U i ⊓ U' i)
  have hk (i) : K ≤ U i ⊓ U' i := hKU.trans (Finset.inf_le (Finset.mem_univ i))
  let M : ι → Type v := fun i => fixedVectors (π i) K.toSubgroup
  let a (i) : M i := ⟨v i, fun k => hU i ⟨k.val, ((hk i) k.property).1⟩⟩
  let b (i) : M i := ⟨T i (v i), fun k => hU' i ⟨k.val, ((hk i) k.property).2⟩⟩
  let C := HeckeAlgebra.Corner μ K hK
  let : ∀ i, Module C (M i) := fun i => cornerModule μ (π i) (hπ i).1 K hK
  have : ∀ i, IsScalarTower ℂ C (M i) :=
    fun i => cornerModule_isScalarTower μ (π i) (hπ i).1 K hK
  have : ∀ i, FiniteDimensional ℂ (M i) := fun i => (hπ i).2 K
  have : ∀ i, IsSimpleModule C (M i) := by
    intro i
    exact CompactCoefficientClass.isSimpleModule_fixedVectors μ (π i) (hπ i).1 K hK (hirr i)
      ((Submodule.ne_bot_iff _).mpr ⟨_, (b i).property, hv i⟩)
  have hcorner : Pairwise fun i j => ¬ Nonempty (M i ≃ₗ[C] M j) := by
    intro i j hij ⟨φ⟩
    apply hne hij
    have hb : (φ (b i)).val ≠ 0 := by
      intro h
      exact hv i (congrArg Subtype.val (φ.map_eq_zero_iff.mp (Subtype.ext h)))
    refine nonempty_equiv_of_cornerAction_eq_zero_iff μ K hK
      (hπ i).1 (hirr i) (hπ j).1 (hirr j) (b i) (φ (b i)) (hv i) hb ?_
    intro e
    have hφ : φ (cornerAction μ (π i) (hπ i).1 K hK e (b i)) =
        cornerAction μ (π j) (hπ j).1 K hK e (φ (b i)) := φ.map_smul e (b i)
    rw [← hφ, φ.map_eq_zero_iff]
  let j : ι := Classical.arbitrary ι
  obtain ⟨r, hr⟩ := FiniteSimpleTrace.exists_action_projection M hcorner j
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ
    (show b j ≠ 0 from fun e => hv j (congrArg Subtype.val e))
  obtain ⟨s, hs⟩ := RankOneGraded.exists_forall_eq_smul_of_isSimpleModule
    (A := C) (ℓ.smulRight (a j))
  let f := HeckeAlgebra.toTestFunction μ (HeckeAlgebra.Corner.toHeckeAlgebra μ K hK (r * s))
  have hop (i) (x : V i) : (Character.finiteRankIntegratedAction μ (π i) (hπ i) f).val x =
      (cornerAction μ (π i) (hπ i).1 K hK r
        (cornerAction μ (π i) (hπ i).1 K hK s
          (fixedProjection μ (π i) (hπ i).1 K hK x))).val := by
    have h := corner_on_space μ (π i) (hπ i) K hK (r * s) x
    rw [map_mul (cornerAction μ (π i) (hπ i).1 K hK), Module.End.mul_apply] at h
    exact h
  have hzero (i) (hi : i ≠ j) : traceInsertion μ (π i) (hπ i) (T i) f = 0 := by
    have hri : cornerAction μ (π i) (hπ i).1 K hK r = 0 := by
      exact (hr i).trans (ite_eq_right hi)
    change twistedDistribution μ (π i) (hπ i) (T i) f = 0
    rw [twistedDistribution_apply]
    refine (congrArg FiniteRankEnd.trace ?_).trans (map_zero _)
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact (hop i (T i x)).trans (by rw [hri]; rfl)
  have hone : traceInsertion μ (π j) (hπ j) (T j) f = 1 := by
    have hrj : cornerAction μ (π j) (hπ j).1 K hK r = LinearMap.id := by
      exact (hr j).trans (ite_eq_left rfl)
    have hsj : cornerAction μ (π j) (hπ j).1 K hK s = ℓ.smulRight (a j) :=
      LinearMap.ext fun x => (hs x).symm
    let t := ℓ ∘ₗ fixedProjection μ (π j) (hπ j).1 K hK ∘ₗ T j
    have ht' : t (v j) = 1 := by
      change ℓ (fixedProjection μ (π j) (hπ j).1 K hK (b j).val) = 1
      rw [fixedProjection_fixed, hℓ]
    change twistedDistribution μ (π j) (hπ j) (T j) f = 1
    rw [twistedDistribution_apply, ← ht', ← FiniteRankEnd.trace_rankOne t (v j)]
    apply congrArg FiniteRankEnd.trace
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    exact (hop j (T j x)).trans (by rw [hrj, hsj]; rfl)
  intro h
  have hsum := LinearMap.congr_fun h f
  rw [LinearMap.sum_apply, Finset.sum_eq_single j (fun i _ hi => hzero i hi)
    (by simp), hone, LinearMap.zero_apply] at hsum
  exact one_ne_zero hsum

include hirr hne in
/-- Linear data on the endomorphism spaces of representatives of distinct
irreducible classes can be read from the corresponding trace distributions. -/
theorem extend_traceInsertion {Y : Type w} [AddCommGroup Y] [Module ℂ Y]
    (J : ∀ i, Module.End ℂ (V i) →ₗ[ℂ] Y) :
    ∃ w : Distribution G →ₗ[ℂ] Y, ∀ i T, w (twistedDistribution μ (π i) (hπ i) T) = J i T := by
  let D := DirectSum.toModule ℂ ι (Distribution G) (fun i => traceInsertion μ (π i) (hπ i))
  have hker : LinearMap.ker D = ⊥ := by
    apply bot_unique
    intro x hx
    have hx' := LinearMap.mem_ker.mp hx
    have hsum : (∑ i ∈ x.support, traceInsertion μ (π i) (hπ i) (x i)) = 0 := by
      have he := congrArg D (DirectSum.sum_support_of x)
      rw [map_sum, hx'] at he
      exact (Finset.sum_congr rfl fun i _ => (DirectSum.toModule_lof (R := ℂ)
        (φ := fun j => traceInsertion μ (π j) (hπ j)) i (x i)).symm).trans he
    apply (Submodule.mem_bot ℂ).mpr
    apply DirectSum.ext
    intro j
    change x j = 0
    by_contra hj
    have : Nonempty (↥x.support) := ⟨⟨j, DFinsupp.mem_support_iff.mpr hj⟩⟩
    apply sum_traceInsertion_ne_zero μ (fun i : x.support => π i.val)
      (fun i => hπ i.val) (fun i => hirr i.val)
      (fun i j hij => hne (fun e => hij (Subtype.ext e)))
      (fun i => x i.val) (fun i => DFinsupp.mem_support_iff.mp i.property)
    exact (Finset.sum_coe_sort x.support (fun i => traceInsertion μ (π i) (hπ i) (x i))).trans hsum
  refine ⟨(DirectSum.toModule ℂ ι Y J).comp D.leftInverse, fun i T => ?_⟩
  let z := DirectSum.lof ℂ ι (fun i => Module.End ℂ (V i)) i T
  have hz : D z = twistedDistribution μ (π i) (hπ i) T :=
    DirectSum.toModule_lof (R := ℂ) (φ := fun j => traceInsertion μ (π j) (hπ j)) i T
  rw [← hz, LinearMap.comp_apply, LinearMap.leftInverse_apply_of_inj hker]
  exact DirectSum.toModule_lof (R := ℂ) (φ := J) i T

end Langlands.Stabilization.Local.WeightedPadic
