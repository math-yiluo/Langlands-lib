import Langlands.Endoscopy.EllipticSL2.RealProductQuadraticExpansion

/-! # Determination of mixed torus distributions by products of tests -/

noncomputable section
open scoped QuadraticAlgebra Topology
open Langlands.HarmonicAnalysis Langlands.Global
open Langlands.Endoscopy.TransferFactor.ArchCentral

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
set_option autoImplicit false
attribute [local instance high] torusTopology
attribute [local instance] torus_t2

variable {K : Type} [Field K] [NumberField K] {I J H H' : Type*}
  (r : I ↪ RealPlace K) {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}

/-- A product of real torus tests with one finite test. -/
abbrev PureTorus (d : K) (S : Finset (FinitePlace K)) :=
  Tests (radicands r d) × SchwartzBruhat (Coordinates S)

variable [Fintype I] [Nonempty I] [∀ i, Fact (¬ IsSquare (radicands r d i))]
  (hW : IsOpen W) {z : J → Points (radicands r d)}
  (hz : ∀ j i, (z j i).val.val.im = 0) (hinj : Function.Injective z)

/-- Regular rational evaluations of a pure torus test. -/
def torusRows (d : K) (W : Set (Coordinates S)) (y : PureTorus r d S) (v : Row d W) : ℂ :=
  sample (finiteTest d W) y.2 v * ev y.1 (realPart r v)

include hW hz in
theorem isolate_regular (s : Finset (Row d W)) (v : Row d W) :
    ∃ y : PureTorus r d S, torusRows r d W y v = 1 ∧
      (∀ w ∈ s, w ≠ v → torusRows r d W y w = 0) ∧ ∀ j, ev y.1 (z j) = 0 := by
  classical
  let F := realPart r '' (↑(s.erase v) : Set (Row d W))
  have hF : IsClosed F := ((s.erase v).finite_toSet.image (realPart r)).isClosed
  have hn : realPart r v ∉ F := by
    rintro ⟨w, hw, he⟩
    exact (Finset.mem_erase.mp hw).1 (Subtype.ext (atReal_injective r he))
  obtain ⟨g, hg, hg'⟩ := product_bump (Filter.inter_mem
    ((open_regularLocus _).mem_nhds (realPart_regular r v)) (hF.isOpen_compl.mem_nhds hn))
  obtain ⟨f, _, hf, _⟩ := finiteTest_separates hW ∅ (localize v)
  refine ⟨(g, f), ?_, ?_, ?_⟩
  · change finiteTest d W f (localize v) * ev g (realPart r v) = 1
    rw [hf, hg, mul_one]
  · intro w hw hne
    have ho : realPart r w ∈ F := ⟨w, Finset.mem_erase.mpr ⟨hne, hw⟩, rfl⟩
    exact mul_eq_zero_of_right _ (hg' _ fun h => h.2 ho)
  · intro j
    let i := Classical.choice ‹Nonempty I›
    exact hg' _ fun h => h.1 i (hz j i)

variable [Fintype J]

include hW hz hinj in
theorem torusExpansion_injective {b b' : Row d W →₀ ℂ} {c c' : J → LocalRow d W →₀ ℂ}
    (he : torusExpansion r c b (z := z) id = torusExpansion r c' b' (z := z) id) :
    b = b' ∧ c = c' := by
  classical
  have hb : b = b' := by
    ext v
    obtain ⟨y, hv, ho, hz'⟩ := isolate_regular r hW hz (b.support ∪ b'.support) v
    have aux (a : Row d W →₀ ℂ) (ha : a.support ⊆ b.support ∪ b'.support)
        (m : J → LocalRow d W →₀ ℂ) :
        torusExpansion r m a (z := z) id y = a v := by
      have hm : distribution (z ∘ id) (fun k => finiteDistribution (m k) y.2) y.1 = 0 :=
        Finset.sum_eq_zero fun j _ => mul_eq_zero_of_right _ (hz' j)
      rw [torusExpansion, hm, add_zero]
      change Finsupp.linearCombination ℂ (torusRows r d W y) a = _
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_eq_single v]
      · rw [hv, smul_eq_mul, mul_one]
      · intro w hw hn
        rw [ho w (ha hw) hn, smul_zero]
      · intro hn
        rw [Finsupp.notMem_support_iff.mp hn, zero_smul]
    rw [← aux b Finset.subset_union_left c, ← aux b' Finset.subset_union_right c', he]
  subst b'
  refine ⟨rfl, ?_⟩
  funext j
  apply finiteDistribution_injective hW
  funext f
  let F := z '' {k | k ≠ j}
  have hF : IsClosed F := ((Set.toFinite {k | k ≠ j}).image z).isClosed
  have hn : z j ∉ F := fun ⟨k, hk, h⟩ => hk (hinj h)
  obtain ⟨g, hg, hg'⟩ := product_bump (hF.isOpen_compl.mem_nhds hn)
  have aux (m : J → LocalRow d W →₀ ℂ) :
      distribution (z ∘ id) (fun k => finiteDistribution (m k) f) g =
        finiteDistribution (m j) f := by
    rw [distribution, Finset.sum_eq_single j]
    · rw [Function.comp_apply, id_eq, hg, mul_one]
    · intro k _ h
      exact mul_eq_zero_of_right _ (hg' (z k) fun h' => h' ⟨k, h, rfl⟩)
    · simp
  rw [← aux c, ← aux c']
  exact add_left_cancel (congrFun he (g, f))

variable [Fintype H] (π : H → J) (c : H → LocalRow d W →₀ ℂ) (b : Row d W →₀ ℂ)

section
variable [DecidableEq J]

omit [Nonempty I] [∀ i, Fact (¬ IsSquare (radicands r d i))] in
theorem torusExpansion_collect :
    torusExpansion r c b (z := z) π =
      torusExpansion r (gather π 1 c) b (z := z) id := by
  funext y
  simp only [torusExpansion, distribution_collect π, finiteDistribution_gather, Pi.one_apply,
    mul_one, Function.comp_id]

include hW hz hinj in
theorem torusExpansion_eq_iff [Fintype H'] (π' : H' → J) (c' : H' → LocalRow d W →₀ ℂ)
    (b' : Row d W →₀ ℂ) :
    torusExpansion r c b (z := z) π = torusExpansion r c' b' (z := z) π' ↔
      b = b' ∧ gather π 1 c = gather π' 1 c' := by
  rw [torusExpansion_collect r π, torusExpansion_collect r π']
  exact ⟨torusExpansion_injective r hW hz hinj, fun ⟨h, h'⟩ => by rw [h, h']⟩
end

omit [Fintype J] in
include hW in
theorem torusExpansion_interpolates [Fact (¬ IsSquare d)] :
    Interpolates (torusRows r d W) (torusExpansion r c b (z := z) π) := by
  have hs : Interpolates (torusRows r d W) (fun y =>
      distribution (z ∘ π) (fun k => finiteDistribution (c k) y.2) y.1) :=
    Interpolates.sum (b := fun k (y : PureTorus r d S) =>
      finiteDistribution (c k) y.2 * ev y.1 (z (π k))) fun k =>
        interpolate_factor r hW _ (sample_continuous _ finiteTest_continuous) id (z (π k))
          (interpolate_finiteDistribution hW (c k))
  intro F
  obtain ⟨q, hq⟩ := hs F
  refine ⟨b + q, fun y hy => ?_⟩
  rw [map_add, hq y hy]
  rfl

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic
