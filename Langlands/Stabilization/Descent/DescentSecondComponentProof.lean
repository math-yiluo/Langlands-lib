import Langlands.Stabilization.Descent.DescentSecondComponent
import Langlands.Stabilization.Descent.DescentCentralPairProof
import Langlands.Stabilization.Descent.DescentCentralProductProof

/-! # The second component modulo the global image -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic Endoscopy.TwistedConjugacy

universe u v

variable {Γ S G : Type u} [Group Γ] [TopologicalSpace Γ] [Group S] [Group G]
  [MulDistribMulAction Γ S] [MulDistribMulAction Γ G] {D : CoeffComplex Γ}
  {P : DescentCover D S G} [Subsingleton D.A]

namespace DescentPlace

variable (p : DescentPlace P)

private theorem restrict_pair {t : D.cycles} {z : D.C} {y : S}
    (ht : P.IsPair z 1 y 1 t) :
    p.Q.IsPair (p.L.c z) 1 (p.L.sc y) 1 (p.L.cycles t) := by
  refine ⟨rfl, ?_, fun σ => ?_⟩
  · change p.L.c t.val.2.2 = _
    rw [ht.2.1, div_one, div_one]
  · change p.Q.b (p.L.b (t.val.2.1 (p.L.ρ σ))) = _
    rw [← p.L.squareB, ht.2.2]
    simp [p.L.actSC]

private theorem compare_local {g : fixedGroup Γ G} {z : D.C} {y : S} {t : D.cycles}
    (hg : P.c z * P.π y = g.val) (ht : P.IsPair z 1 y 1 t)
    {a b : fixedGroup p.Λ p.H} (h : fixedGroup p.Λ p.T)
    (he : a.val = b.val * p.Q.π h.val * p.base g.val)
    {za wa zb wb : p.E.C} {ya xa yb xb : p.T} {ra rb : p.E.cycles}
    (ha : p.Q.c za * p.Q.π ya = p.Q.c wa * p.Q.π xa * a.val)
    (hb : p.Q.c zb * p.Q.π yb = p.Q.c wb * p.Q.π xb * b.val)
    (hra : p.Q.IsPair za wa ya xa ra) (hrb : p.Q.IsPair zb wb yb xb rb) :
    p.E.classOf ra / p.E.classOf rb = p.L.onH0 (D.classOf t) := by
  obtain ⟨ab, hab, -⟩ := descentCentralPair p.Λ p.E p.T p.H p.Q
  let d : fixedGroup p.Λ p.H :=
    ⟨p.base g.val, fun σ => by rw [← p.act, g.property]⟩
  let e : fixedGroup p.Λ p.H :=
    ⟨p.Q.π h.val, fun σ => by rw [← p.Q.equivariant, h.property]⟩
  have ha' : a = b * e * d := Subtype.ext he
  have hd : p.Q.c (p.L.c z) * p.Q.π (p.L.sc y) = p.Q.c 1 * p.Q.π 1 * d.val := by
    rw [← p.center, ← p.cover, ← map_mul, hg, map_one, map_one, one_mul, one_mul]
  have he' : p.Q.c 1 * p.Q.π h.val = p.Q.c 1 * p.Q.π 1 * e.val := by
    rw [map_one p.Q.π, mul_one]
  have hp : p.Q.IsPair 1 1 h.val 1 1 := by
    refine ⟨rfl, ?_, fun σ => ?_⟩
    · exact (div_one _).symm
    · change p.Q.b 1 = _
      rw [h.property, map_one, smul_one, inv_one, mul_one, one_mul, mul_inv_cancel]
  have hk : ab e = 1 :=
    ((hab e _ _ _ _ he').2 _ hp).symm.trans (map_one _)
  have hx : p.L.onH0 (D.classOf t) = ab d :=
    (hab d _ _ _ _ hd).2 _ (p.restrict_pair ht)
  rw [(hab a _ _ _ _ ha).2 _ hra, (hab b _ _ _ _ hb).2 _ hrb, hx, ha', map_mul,
    map_mul, hk, mul_one, mul_comm, mul_div_cancel_right]

end DescentPlace

namespace DescentAdelic

variable {V : Type v} (A : DescentAdelic P V)

private theorem equal_of_global (a b : A.Adeles) (t : D.cycles)
    (h : ∀ v, a v / b v = (A.place v).push.onH0 ((A.place v).L.onH0 (D.classOf t))) :
    QuotientGroup.mk' A.diagonal.range a = QuotientGroup.mk' A.diagonal.range b := by
  rw [← div_eq_one, ← map_div (QuotientGroup.mk' A.diagonal.range) a b]
  apply (QuotientGroup.eq_one_iff _).mpr
  refine ⟨A.push.onH0 (D.classOf t), ?_⟩
  apply RestrictedProduct.ext
  intro v
  exact (A.square v _).trans (h v).symm

private theorem change_choice (a b : A.Choice) (g : fixedGroup Γ G)
    (h : ∀ v, fixedGroup (A.place v).Λ (A.place v).T)
    (he : ∀ v, (a.g v).val = (b.g v).val * (A.place v).Q.π (h v).val *
      (A.place v).base g.val) : a.second = b.second := by
  obtain ⟨z, y, hg⟩ := P.factors g.val
  obtain ⟨_, hab, -⟩ := descentCentralPair Γ D S G P
  obtain ⟨t, ht⟩ := (hab g z 1 y 1 (by simp [hg])).1
  apply A.equal_of_global a.value b.value t
  intro v
  have hv := (A.place v).compare_local hg ht (h v) (he v)
    (a.factor v) (b.factor v) (a.pair v) (b.pair v)
  rw [← hv, map_div]
  rfl

private theorem multiply (a b c : A.Choice) (h : a.Product b c) :
    a.second * b.second = c.second := by
  obtain ⟨hu, hc, hi, hw, hy, hk⟩ := h
  obtain ⟨t, _, _, _, ht⟩ :=
    descentCentralProduct Γ D S G P a.z b.z c.z a.y b.y c.y hu hc
  unfold Choice.second
  rw [← map_mul]
  apply A.equal_of_global _ _ t
  intro v
  have hr := c.pair v
  rw [hw, hy, hk] at hr
  have hv := (ht _ _ _ _ (A.place v).Q (A.place v).L _ _ _ _ _ _ _ _ _
    (a.central v) (b.central v) (hi v) (a.pair v) (b.pair v) hr).2
  rw [← hv, map_div, map_mul]
  rfl

end DescentAdelic

/-- The adelic second component is unchanged by rational translations
and local simply connected factors, and preserves the prescribed products. -/
theorem descentSecondComponent : DescentSecondComponentStatement.{u,v} := by
  intro Γ _ _ D _ S G _ _ _ _ P V A
  exact ⟨A.change_choice, A.multiply⟩

end Langlands.Stabilization.Descent
