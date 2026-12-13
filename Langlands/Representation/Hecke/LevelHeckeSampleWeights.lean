import Langlands.Representation.Hecke.LevelHeckeIntegralForm
import Langlands.Representation.Hecke.LevelHeckeSampleLimit

/-! # Integral weights for sampling a level Hecke algebra -/

noncomputable section

namespace Langlands.Shimura.LevelHecke

open Filter Finset

variable {G F : Type*} [Group G] [Field F]

private theorem compare_sums {H : Type*} [Group H] (N J : Subgroup H) [N.Normal]
    [Fintype (H ⧸ N)] [Fintype (H ⧸ J)] (f : H → ℤ)
    (hn : ∀ t : H, ∀ n : N, f (t * n) = f t) (hj : ∀ t : H, ∀ j : J, f (t * j) = f t) :
    (Fintype.card (H ⧸ N) : ℤ) * (∑ y : H ⧸ J, f y.out) =
      (Fintype.card (H ⧸ J) : ℤ) * (∑ x : H ⧸ N, f x.out) := by
  have hy (x : H ⧸ N) : (∑ y : H ⧸ J, f (x.out * y.out)) = ∑ y : H ⧸ J, f y.out := by
    refine Fintype.sum_equiv (MulAction.toPerm x.out) _ _ ?_
    intro y
    have he : MulAction.toPerm x.out y = (↑(x.out * y.out) : H ⧸ J) := by
      change x.out • y = x.out • (↑y.out : H ⧸ J)
      rw [QuotientGroup.out_eq']
    obtain ⟨j, h⟩ := QuotientGroup.mk_out_eq_mul (s := J) (x.out * y.out)
    rw [he, h, hj]
  have hx (y : H ⧸ J) : (∑ x : H ⧸ N, f (x.out * y.out)) = ∑ x : H ⧸ N, f x.out := by
    refine Fintype.sum_equiv (Equiv.mulRight (↑y.out : H ⧸ N)) _ _ ?_
    intro x
    have he : Equiv.mulRight (↑y.out : H ⧸ N) x = (↑(x.out * y.out) : H ⧸ N) := by
      rw [QuotientGroup.mk_mul, QuotientGroup.out_eq']; rfl
    obtain ⟨n, h⟩ := QuotientGroup.mk_out_eq_mul (s := N) (x.out * y.out)
    rw [he, h, hn]
  calc
    _ = ∑ x : H ⧸ N, ∑ y : H ⧸ J, f (x.out * y.out) := by simp [hy]
    _ = _ := by rw [sum_comm]; simp [hx]

variable [TopologicalSpace G] [IsTopologicalGroup G] {K : CompactOpenLevel G}
    (N : Subgroup K.subgroup) [Fintype (K.subgroup ⧸ N)]

/-- The unnormalized sum against an integer-valued test at level `N`. -/
def integralSampleWeight (a : LevelHeckeAlgebra ℤ K.subgroup) (T : G → ℤ) : ℤ :=
  ∑ q ∈ a.val.support, a.val q * ∑ x : K.subgroup ⧸ N, T (q.out * (x.out : G))

theorem integralMap_val (a : LevelHeckeAlgebra ℤ K.subgroup) (q : G ⧸ K.subgroup) :
    (integralMap F K a).val q = (a.val q : F) := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    have he := integralMap_repr F K a (DoubleCoset.mk K.subgroup K.subgroup g)
    change (heckeBasis F K K).repr (integralMap F K a) (DoubleCoset.mk K.subgroup K.subgroup g) =
      (((heckeBasis ℤ K K).repr a (DoubleCoset.mk K.subgroup K.subgroup g) : ℤ) : F) at he
    erw [heckeBasis_repr_mk, heckeBasis_repr_mk] at he
    exact he

variable (J : Subgroup K.subgroup) [Fintype (K.subgroup ⧸ J)]

theorem levelSample_integralMap [N.Normal] (hJ : (Fintype.card (K.subgroup ⧸ J) : F) ≠ 0)
    (a : LevelHeckeAlgebra ℤ K.subgroup) (T : G → ℤ)
    (hn : ∀ q ∈ a.val.support, ∀ t : K.subgroup, ∀ n : N,
      T (q.out * (t : G) * (n.val : G)) = T (q.out * (t : G)))
    (hj : ∀ q ∈ a.val.support, ∀ t : K.subgroup, ∀ j : J,
      T (q.out * (t : G) * (j.val : G)) = T (q.out * (t : G))) :
    (Fintype.card (K.subgroup ⧸ N) : F) *
      levelSample J (integralMap F K a) (fun g => (T g : F)) 1 =
        (integralSampleWeight N a T : F) := by
  have hs : (integralMap F K a).val.support ⊆ a.val.support := by
    intro q hq
    rw [Finsupp.mem_support_iff, integralMap_val] at hq
    exact Finsupp.mem_support_iff.mpr fun h => hq (by rw [h, Int.cast_zero])
  rw [levelSample_eq, sum_subset hs (by
    intro q _ hq
    rw [Finsupp.notMem_support_iff.mp hq, zero_mul]), mul_sum, integralSampleWeight, Int.cast_sum]
  refine sum_congr rfl fun q hq => ?_
  have he := compare_sums N J (fun t => T (q.out * (t : G)))
    (fun t n => by rw [Subgroup.coe_mul, ← mul_assoc, hn q hq])
    (fun t j => by rw [Subgroup.coe_mul, ← mul_assoc, hj q hq])
  have hc := congrArg (fun z : ℤ => (z : F)) he
  simp only [Int.cast_mul, Int.cast_natCast, Int.cast_sum] at hc
  rw [integralMap_val, one_mul, cosetSample, Int.cast_mul, Int.cast_sum, mul_left_comm,
    mul_left_comm (↑(Fintype.card (K.subgroup ⧸ N)) : F), hc, inv_mul_cancel_left₀ hJ]

open scoped Pointwise

local notation "Ω" => DoubleCoset.Quotient (K.subgroup : Set G) K.subgroup

/-- The union of the double cosets indexed by a finite set, expressed in terms
of the single-coset supports of the integral basis vectors. -/
def sampleRegion (s : Finset Ω) : Set G :=
  ⋃ t ∈ s, (Quotient.out '' ((heckeAlgebraBasis ℤ K t).val.support : Set (G ⧸ K.subgroup))) *
    (K.subgroup : Set G)

theorem sampleRegion_compact (s : Finset Ω) : IsCompact (sampleRegion s) := by
  apply Finset.isCompact_biUnion
  intro t _
  exact ((heckeAlgebraBasis ℤ K t).val.support.finite_toSet.image _).isCompact.mul K.isCompact

theorem mem_sampleRegion {s : Finset Ω} {t : Ω} (ht : t ∈ s)
    {q : G ⧸ K.subgroup} (hq : q ∈ (heckeAlgebraBasis ℤ K t).val.support) (k : K.subgroup) :
    q.out * (k : G) ∈ sampleRegion s :=
  Set.mem_iUnion₂.mpr ⟨t, ht, q.out, ⟨q, hq, rfl⟩, k, k.property, rfl⟩

variable {I : Type*} {l : Filter I} {D : I → Subgroup K.subgroup}
    [∀ i, Fintype (K.subgroup ⧸ D i)]

/-- A common integer weight for each double coset computes all sufficiently
fine samples after multiplication by one fixed index. Only the values of the
test on the chosen finite union of double cosets matter. -/
theorem eventually_levelSample_eq_weights [N.Normal] (hD : ShrinksToOne l D)
    (hi : ∀ᶠ i in l, (Fintype.card (K.subgroup ⧸ D i) : F) ≠ 0)
    (s : Finset Ω) (z : Ω → F) {T : G → ℤ} (hT : IsLocallyConstant T)
    (hn : ∀ g ∈ sampleRegion s, ∀ n : N, T (g * (n.val : G)) = T g)
    (U : G → F) (hu : ∀ g ∈ sampleRegion s, U g = T g) :
    ∀ᶠ i in l, (Fintype.card (K.subgroup ⧸ N) : F) * levelSample (D i)
      (∑ t ∈ s, z t • heckeAlgebraBasis F K t) U 1 =
        ∑ t ∈ s, integralSampleWeight N (heckeAlgebraBasis ℤ K t) T • z t := by
  filter_upwards [hi, hD.eventually_constant hT (sampleRegion_compact s)] with i hi' he
  rw [← levelSampleLinear_apply, map_sum, mul_sum]
  refine sum_congr rfl fun t ht => ?_
  rw [map_smul, smul_eq_mul, levelSampleLinear_apply, mul_left_comm, zsmul_eq_mul,
    mul_comm _ (z t), ← integralMap_basis F K t]
  congr 1
  let a := heckeAlgebraBasis ℤ K t
  have hw := levelSample_integralMap N (D i) hi' a T
    (fun q hq k => hn _ (mem_sampleRegion ht hq k))
    (fun q hq k => he _ (mem_sampleRegion ht hq k))
  rw [← hw]
  congr 1
  rw [levelSample_eq, levelSample_eq]
  refine sum_congr rfl fun q hq => ?_
  have hqa : q ∈ a.val.support := by
    rw [Finsupp.mem_support_iff, integralMap_val] at hq
    exact Finsupp.mem_support_iff.mpr fun h => hq (by rw [h, Int.cast_zero])
  rw [one_mul]
  unfold cosetSample
  congr 2
  exact sum_congr rfl fun y _ => hu _ (mem_sampleRegion ht hqa y.out)

end Langlands.Shimura.LevelHecke
