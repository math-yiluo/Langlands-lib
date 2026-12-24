import Langlands.Endoscopy.Weighted.ChamberRestriction
import Langlands.Endoscopy.Weighted.SegmentFaces

/-! # Restricting a block of chamber heights to global directions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.ChamberRestriction
open MeasureTheory GMFamily Classical ChamberWeight
open scoped RealInnerProductSpace
universe u u' v w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {E : Type u} {E' : Type u'} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
  [FiniteDimensional ℝ E'] {R : Finset E} {S : Finset E'}
  {a : Submodule ℝ E} {b : Submodule ℝ E'} (C : ChamberRestriction R a S b)

/-- If only two values occur, selecting chambers still realizes the
projection of each value, including when the projections coincide. -/
private theorem select (hr : IsRootSet R) {Y : Finset E' → b} (hy : SupportsChambers S b Y)
    {p q : b} (hp : ∃ Q ∈ parabolics S b, Y Q = p)
    (ht : ∀ Q ∈ parabolics S b, Y Q = p ∨ Y Q = q) :
    ∃ P ∈ parabolics R a, C.project (Y (C.chamber P)) = C.project p := by
  obtain ⟨Q, hQ, he⟩ := hp
  let x := C.project p - C.project q
  obtain ⟨P, hP, hx⟩ := exists_parabolic_posSet_subset hr x.property
  refine ⟨P, hP, ?_⟩
  rcases ht _ (C.mem P hP) with h | h
  · rw [h]
  have hm := C.maximizes hy x hP hx hQ
  rw [he, h] at hm
  have hz : x = 0 := by
    by_contra hn
    have hh : ⟪x, C.project p - C.project q⟫ ≤ 0 := by
      rw [inner_sub_right]
      exact sub_nonpos.mpr hm
    exact (real_inner_self_pos.mpr hn).not_ge hh
  rw [h, sub_eq_zero.mp hz]

theorem endpoints (hr : IsRootSet R) {Y : Finset E' → b} (hy : SupportsChambers S b Y)
    {x : b} {t : ℝ} {y : E'} (he : Set.range (fun P : parabolics S b => (Y P.val : E')) =
      Set.range (ends (fun _ : Unit => y) x.val t)) (d : ℝ) :
    ∃ z, Set.range (fun P : parabolics R a => (C.heights d Y P.val : E)) =
      Set.range (ends (fun _ : Unit => z) (C.project x).val (d * t)) := by
  obtain ⟨P, hP⟩ := he.ge (Set.mem_range_self ((), false))
  change (Y P.val : E') = y at hP
  subst y
  let p := Y P.val
  let q := p + t • x
  obtain ⟨Q, hQ⟩ := he.ge (Set.mem_range_self ((), true))
  have hq : Y Q.val = q := Subtype.ext hQ
  have ht (T) (hT : T ∈ parabolics S b) : Y T = p ∨ Y T = q := by
    obtain ⟨⟨_, i⟩, hi⟩ := he.le (Set.mem_range_self (⟨T, hT⟩ : parabolics S b))
    cases i
    · exact Or.inl (Subtype.ext hi.symm)
    · exact Or.inr (Subtype.ext hi.symm)
  have hscale : (↑(d • C.project q) : E) =
      (↑(d • C.project p) : E) + (d * t) • (C.project x).val := by
    simp only [q, map_add, map_smul, smul_add, smul_smul, Submodule.coe_add, Submodule.coe_smul_of_tower]
  refine ⟨(↑(d • C.project p) : E), Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨T, rfl⟩
    rcases ht _ (C.mem _ T.property) with h | h
    · exact ⟨((), false), by simp only [heights, h, ends, Bool.false_eq_true, ↓reduceIte]⟩
    · exact ⟨((), true), by simp only [heights, h, hscale, ends, ↓reduceIte]⟩
  rintro _ ⟨⟨_, i⟩, rfl⟩
  cases i
  · obtain ⟨T, hT, h⟩ := C.select hr hy (p := p) ⟨P.val, P.property, rfl⟩ ht
    exact ⟨⟨T, hT⟩, by simp only [heights, h, ends, Bool.false_eq_true, ↓reduceIte]⟩
  · obtain ⟨T, hT, h⟩ := C.select hr hy (q := p) ⟨Q.val, Q.property, hq⟩
      (fun U hu => (ht U hu).symm)
    exact ⟨⟨T, hT⟩, by simp only [heights, h, hscale, ends, ↓reduceIte]⟩

/-- Keep the class densities and quotient measures and change the heights
by restriction of chambers, adjoint projection and degree scaling. -/
def block (d : ℝ) (B : HeightBlock.{u',v,w} b) : HeightBlock.{u,v,w} a where
  C := B.C
  X := B.X
  ν := B.ν
  f := B.f
  H c u := C.heights d (B.H c u)

variable {d : ℝ} {B : HeightBlock.{u',v,w} b}

theorem block_mass : (C.block d B).mass = B.mass := rfl

theorem constant (h : B.ConstantHeights S) : (C.block d B).ConstantHeights R := by
  intro c
  filter_upwards [h c] with u hu
  intro hf
  obtain ⟨y, hy⟩ := hu hf
  refine ⟨d • C.project y, fun P hp => ?_⟩
  change d • C.project (B.H c u (C.chamber P)) = _
  rw [hy _ (C.mem _ hp)]

theorem neg_heights (Y : Finset E' → b) : -(C.heights d Y) = C.heights d (-Y) := by
  funext P
  simp [heights]

theorem segment (hr : IsRootSet R) (hs : IsRootSet S) (hb : IsLeviSpace S b)
    (hd : 0 ≤ d) (hB : B.Admissible S) {x : b} {t : ∀ c, B.X c → ℝ}
    (ht : B.SegmentHeights S x.val t) :
    (C.block d B).SegmentHeights R (C.project x).val (fun c u => d * t c u) := by
  intro c
  filter_upwards [ht c] with u hu
  intro hf
  obtain ⟨ht', y, he⟩ := hu hf
  refine ⟨mul_nonneg hd ht', ?_⟩
  change ∃ z, Set.range (fun P : parabolics R a => (↑((-(C.heights d (B.H c u))) P.val) : E)) = _
  rw [C.neg_heights]
  exact C.endpoints hr (SupportsChambers.of_positive hs hb (hB.positive c u hf)) he d

theorem block_moment (t : ∀ c, B.X c → ℝ) :
    (C.block d B).moment (fun c u => d * t c u) = d * B.moment t := by
  unfold HeightBlock.moment
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← integral_const_mul]
  simp only [block, Complex.ofReal_mul, mul_assoc]

end Langlands.Endoscopy.Weighted.ChamberRestriction
