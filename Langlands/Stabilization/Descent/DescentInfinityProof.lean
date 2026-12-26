import Langlands.Stabilization.Descent.DescentInfinity
import Langlands.Stabilization.Descent.DescentSecondComponentProof

/-! # Descent through the signed pairwise relations -/

namespace Langlands.Stabilization.Descent

open TwistedElliptic Endoscopy.TwistedConjugacy

universe u v

namespace DescentDiagram

variable {Q₁ Q₂ Q₃ : Type u} [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q₃]
  (R : DescentDiagram Q₁ Q₂ Q₃)

private theorem identify (a b : Q₁ × Q₂ × Q₃) (i : R.I) (j : R.J) (k : R.K)
    (ha : a.1 = b.1 * (R.l12 i * R.l13 j))
    (hb : a.2.1 = b.2.1 * (R.l23 k / R.r12 i))
    (hc : a.2.2 = b.2.2 * (R.r13 j * R.r23 k)⁻¹) :
    R.project a = R.project b := by
  have he : a = b * R.relations (i,j,k) :=
    Prod.ext ha (Prod.ext hb hc)
  have h : R.project (R.relations (i,j,k)) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨_, rfl⟩
  rw [he, map_mul, h, mul_one]

private theorem descend {U : Type u} [CommGroup U] {X : Type v}
    (cls : X → U) (triple : X → Q₁ × Q₂ × Q₃) (onto : Function.Surjective cls)
    (he : ∀ x y, cls x = cls y → R.project (triple x) = R.project (triple y))
    (hm : ∀ x y, ∃ z, cls z = cls x * cls y ∧ triple z = triple x * triple y) :
    R.Descends cls triple := by
  choose s hs using onto
  let f := fun a => R.project (triple (s a))
  have hf (x) : f (cls x) = R.project (triple x) := he _ _ (hs _)
  have hmul (a b) : f (a * b) = f a * f b := by
    obtain ⟨z, hz, ht⟩ := hm (s a) (s b)
    rw [hs, hs] at hz
    rw [← hz, hf, ht, map_mul]
  have h1 : f 1 = 1 := by
    have h := hmul 1 1
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  refine ⟨⟨⟨f,h1⟩,hmul⟩, hf, ?_⟩
  intro q hq
  apply MonoidHom.ext
  intro a
  exact (congrArg q (hs a)).symm.trans (hq (s a))

end DescentDiagram

namespace DescentAdelic

variable {Γ S G : Type u} [Group Γ] [TopologicalSpace Γ] [Group S] [Group G]
  [MulDistribMulAction Γ S] [MulDistribMulAction Γ G] {D : CoeffComplex Γ}
  {P : DescentCover D S G} [Subsingleton D.A] {V : Type u} {A : DescentAdelic P V}

private theorem compare_pairwise (a b : A.Choice)
    {f e : ∀ v, fixedGroup (A.place v).Λ (A.place v).H} {i k : A.Q₂}
    (hi : A.Represents f i) (hk : A.Represents e k)
    (h : ∀ v, a.g v = b.g v * e v / f v) :
    a.second = b.second * (k / i) := by
  obtain ⟨d, rfl, hd⟩ := hi
  obtain ⟨d', rfl, hd'⟩ := hk
  have hv : a.value = b.value * (d' / d) := by
    apply RestrictedProduct.ext
    intro v
    obtain ⟨z, y, t, hf, ht, he⟩ := hd v
    obtain ⟨z', y', t', hf', ht', he'⟩ := hd' v
    let p := A.place v
    obtain ⟨ab, hab, -⟩ := descentCentralPair p.Λ p.E p.T p.H p.Q
    have hu : p.E.classOf t = ab (f v) :=
      (hab (f v) z 1 y 1 (by simp only [map_one, one_mul]; exact hf)).2 t ht
    have hu' : p.E.classOf t' = ab (e v) :=
      (hab (e v) z' 1 y' 1 (by simp only [map_one, one_mul]; exact hf')).2 t' ht'
    have ha : p.E.classOf (a.r v) = ab (a.g v) :=
      (hab (a.g v) _ _ _ _ (a.factor v)).2 _ (a.pair v)
    have hb : p.E.classOf (b.r v) = ab (b.g v) :=
      (hab (b.g v) _ _ _ _ (b.factor v)).2 _ (b.pair v)
    change p.push.onH0 (p.E.classOf (a.r v)) =
      p.push.onH0 (p.E.classOf (b.r v)) * (d' v / d v)
    rw [he', he, ha, hb, hu', hu, h, map_div, map_mul, map_div, map_mul, div_eq_mul_inv,
      div_eq_mul_inv, mul_assoc]
  unfold Choice.second
  rw [hv, map_mul, map_div]

namespace Representatives

variable {U Q₁ Q₃ : Type u} [CommGroup Q₁] [CommGroup Q₃]
  (R : DescentDiagram Q₁ A.Q₂ Q₃) (C : A.Representatives U Q₁ Q₃)

private theorem change_project {x y : C.X} (h : C.Change R x y) :
    R.project (C.triple x) = R.project (C.triple y) := by
  cases h with
  | rational g h h1 h3 h2 =>
    have he := (descentSecondComponent Γ D S G P V A).1 (C.lifts x) (C.lifts y) g h h2
    exact congrArg R.project (Prod.ext h1 (Prod.ext he h3))
  | pairwise i j k f e hi hk h1 h3 h2 =>
    exact R.identify _ _ i j k h1 (compare_pairwise (C.lifts x) (C.lifts y) hi hk h2) h3

private theorem chain_project {x y : C.X} (h : Relation.EqvGen (C.Change R) x y) :
    R.project (C.triple x) = R.project (C.triple y) := by
  induction h with
  | rel _ _ he => exact change_project R C he
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Representatives
end DescentAdelic

/-- Under the comparison and product-lifting hypotheses the triples
determine the homomorphism of VII.7.6. -/
theorem descentInfinity : DescentInfinityStatement.{u,v} := by
  intro Γ _ _ D _ S G _ _ _ _ P V A U Q₁ Q₃ _ _ _ R C he hm
  apply R.descend C.cls C.triple C.onto
  · exact fun x y h => C.chain_project R (he x y h)
  intro x y
  obtain ⟨z, hz, h1, h3, h2⟩ := hm x y
  have h := (descentSecondComponent Γ D S G P V A).2 _ _ _ h2
  exact ⟨z, hz, Prod.ext h1 (Prod.ext h.symm h3)⟩

end Langlands.Stabilization.Descent
