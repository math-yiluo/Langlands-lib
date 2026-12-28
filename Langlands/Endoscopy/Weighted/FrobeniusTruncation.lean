import Langlands.Endoscopy.Weighted.FrobeniusCosets
import Langlands.Endoscopy.Weighted.CentralizerPointFibres

/-! # Orbits of the truncated twisted fixed points -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.FrobeniusCentralizer.Cosets
universe u t w
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {J G : Type u} [CommGroup J] [Group G] {A : FrobeniusCentralizer J}
  (P : A.Cosets G) (j : J) (I : Type t) (Λ : Type w)

/-- Representatives of the matching integral orbits before truncation, with
truncation tested on translates by their degrees. -/
structure Truncation where
  integral : G ⧸ P.K → Prop
  stable : ∀ t x, integral (P.ι t • x) ↔ integral x
  accepts : G ⧸ P.K → Prop
  rep : I → G ⧸ P.K
  good : ∀ i, integral (rep i)
  matching : ∀ i, P.Matches j (rep i)
  covers : ∀ x, integral x → P.Matches j x → ∃ i t, P.ι t • rep i = x
  separate : ∀ i k t u, P.ι t • rep i = P.ι u • rep k → i = k
  degree : J → Λ
  onto : Function.Surjective degree
  same : ∀ t u, degree t = degree u ↔ t / u ∈ A.zeroDegree
  hits : I → Set Λ
  shift : ∀ i t, accepts (P.ι t • rep i) ↔ degree t ∈ hits i

namespace Truncation
variable {P j I Λ} (W : P.Truncation j I Λ)

/-- Integral, truncated cosets satisfying the exact twisted equation. -/
@[ext] structure Point where
  val : G ⧸ P.K
  good : W.integral val
  solution : P.Solves j val
  inside : W.accepts val

abbrev Index := Σ i, ↥(W.hits i)

def level (i : I) : Subgroup J := (MulAction.stabilizer G (W.rep i)).comap P.ι

private theorem decompose (x : W.Point) : ∃ i t, P.ι t • W.rep i = x.val := by
  refine W.covers _ x.good ((P.matches_iff _ _).mpr ⟨1, A.zeroDegree.one_mem, ?_⟩)
  simpa only [map_one, one_smul] using x.solution

private theorem degree_mul {a : J} (ha : a ∈ A.zeroDegree) (t : J) :
    W.degree (a * t) = W.degree t := (W.same _ _).mpr (by rwa [mul_div_cancel_right])

instance : MulAction A.lifts W.Point where
  smul a x := {
    val := P.ι a.val • x.val
    good := (W.stable _ _).mpr x.good
    solution := (P.solves_translate_iff x.solution _).mpr a.property.2
    inside := by
      obtain ⟨i, t, ht⟩ := W.decompose x
      have h := x.inside
      rw [← ht, W.shift] at h
      rw [← ht, smul_smul, ← map_mul, W.shift, W.degree_mul a.property.1]
      exact h }
  one_smul x := by
    apply Point.ext
    change P.ι 1 • x.val = x.val
    rw [map_one, one_smul]
  mul_smul a b x := by
    apply Point.ext
    change P.ι (a.val * b.val) • x.val = P.ι a.val • P.ι b.val • x.val
    rw [map_mul, mul_smul]

/-- First correct the principal class in degree zero, then move to the given
degree by a fixed element. -/
theorem exists_translate (i : I) (μ : Λ) :
    ∃ t, W.degree t = μ ∧ P.Solves j (P.ι t • W.rep i) := by
  obtain ⟨d, hd, h⟩ := (P.matches_iff _ _).mp (W.matching i)
  obtain ⟨x, rfl⟩ := W.onto μ
  have hx : x ∈ A.zeroDegree ⊔ A.boundary.ker := by rw [boundary, A.full]; trivial
  obtain ⟨y, hy, t, ht, rfl⟩ := Subgroup.mem_sup.mp hx
  refine ⟨t * d, ?_, ?_⟩
  · rw [mul_comm, W.degree_mul hd, W.degree_mul hy]
  · rw [map_mul, mul_smul, P.solves_translate_iff h, MonoidHom.mem_ker.mp ht]
    exact A.principal.one_mem

def translate (p : W.Index) : J := (W.exists_translate p.1 p.2.val).choose

theorem degree_translate (p : W.Index) : W.degree (W.translate p) = p.2.val :=
  (W.exists_translate p.1 p.2.val).choose_spec.1

def base (p : W.Index) : W.Point where
  val := P.ι (W.translate p) • W.rep p.1
  good := (W.stable _ _).mpr (W.good _)
  solution := (W.exists_translate _ _).choose_spec.2
  inside := (W.shift _ _).mpr (by rw [W.degree_translate]; exact p.2.property)

theorem cover (x : W.Point) : ∃ p : W.Index, ∃ a : A.lifts, a • W.base p = x := by
  obtain ⟨i, t, ht⟩ := W.decompose x
  have hh := x.inside
  rw [← ht, W.shift] at hh
  let p : W.Index := ⟨i, W.degree t, hh⟩
  have he : P.ι (t / W.translate p) • (W.base p).val = x.val := by
    change P.ι _ • P.ι (W.translate p) • W.rep i = _
    rw [smul_smul, ← map_mul, div_mul_cancel, ht]
  have ha : t / W.translate p ∈ A.lifts := by
    refine ⟨(W.same _ _).mp ?_, (P.solves_translate_iff (W.base p).solution _).mp ?_⟩
    · exact (W.degree_translate p).symm
    · rw [he]; exact x.solution
  exact ⟨p, ⟨_, ha⟩, Point.ext he⟩

private theorem div_stabilizes {i : I} {t u : J} (h : P.ι t • W.rep i = P.ι u • W.rep i) :
    t / u ∈ W.level i := by
  change P.ι (t / u) • W.rep i = W.rep i
  rw [div_eq_mul_inv, mul_comm, map_mul, map_inv, mul_smul, h, inv_smul_smul]

theorem disjoint (hl : ∀ i, W.level i ≤ A.zeroDegree) (p q : W.Index) (a b : A.lifts)
    (h : a • W.base p = b • W.base q) : p = q := by
  have he : P.ι (a.val * W.translate p) • W.rep p.1 =
      P.ι (b.val * W.translate q) • W.rep q.1 := by
    rw [map_mul, map_mul, mul_smul, mul_smul]
    exact congrArg Point.val h
  obtain ⟨i, μ⟩ := p
  obtain ⟨k, ν⟩ := q
  have hik : i = k := W.separate _ _ _ _ he
  subst k
  have hd := (W.same _ _).mpr (hl _ (W.div_stabilizes he))
  rw [W.degree_mul a.property.1, W.degree_mul b.property.1, W.degree_translate, W.degree_translate] at hd
  exact congrArg (Sigma.mk i) (Subtype.ext hd)

theorem fixes (p : W.Index) (a : A.lifts) :
    a • W.base p = W.base p ↔ a.val ∈ W.level p.1 := by
  rw [Point.ext_iff]
  change P.ι a.val • P.ι (W.translate p) • W.rep p.1 = _ ↔ P.ι a.val • W.rep p.1 = W.rep p.1
  rw [smul_smul, ← map_mul, mul_comm, map_mul, mul_smul]
  exact smul_left_cancel_iff _

variable (K : Subgroup J) (hk : K ≤ A.fixed)
    (hcl : (A.principal ⊓ A.fixed ⊔ K).relIndex A.fixed ≠ 0)
    (hu : Nat.card ↥(A.principal ⊓ K) ≠ 0) [Finite A.coinvariantMap.ker]

/-- The orbits under the group of degree-zero lifts are indexed by a matching
integral orbit and a degree hit. -/
def table (hl : ∀ i, W.level i ≤ K) (hi : ∀ i, (W.level i).relIndex K ≠ 0) :
    (A.quotient K hk hcl hu).OrbitTable W.Index W.Point where
  base p _ := W.base p
  covers x := by
    obtain ⟨p, a, ha⟩ := W.cover x
    exact ⟨p, PUnit.unit, a, ha⟩
  separate p q _ _ a b h :=
    ⟨W.disjoint (fun i => (hl i).trans (hk.trans inf_le_left)) p q a b h,
      @Subsingleton.elim PUnit _ _ _⟩
  level p := (W.level p.1).subgroupOf A.lifts
  fixes p _ a := W.fixes p a
  le p := fun _ h => hl p.1 h
  index p := by
    change ((W.level p.1).subgroupOf A.lifts).relIndex (K.subgroupOf A.lifts) ≠ 0
    rw [Subgroup.relIndex_subgroupOf (hk.trans A.fixed_le)]
    exact hi _

/-- The groupoid cardinality is a weighted sum of degree hits. -/
theorem table_card (hl : ∀ i, W.level i ≤ K) (hi : ∀ i, (W.level i).relIndex K ≠ 0)
    [Fintype I] [∀ i, Fintype ↥(W.hits i)] :
    (W.table K hk hcl hu hl hi).fibres.card =
      (A.quotient K hk hcl hu).factor *
        ∑ i, (Nat.card ↥(W.hits i) : ℂ) * (W.level i).relIndex K := by
  rw [PointFibres.card_eq_sum, Fintype.sum_sigma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [CentralizerQuotient.OrbitTable.mass]
  change (∑ _ : ↥(W.hits i), (A.quotient K hk hcl hu).factor *
      (((W.level i).subgroupOf A.lifts).relIndex (K.subgroupOf A.lifts) : ℂ)) = _
  rw [Subgroup.relIndex_subgroupOf (hk.trans A.fixed_le), Finset.sum_const, Finset.card_univ,
    ← Nat.card_eq_fintype_card, nsmul_eq_mul, mul_left_comm]

end Truncation
end Langlands.Endoscopy.Weighted.FrobeniusCentralizer.Cosets
