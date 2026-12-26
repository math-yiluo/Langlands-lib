import Langlands.Endoscopy.MW.CentralEquivalence
import Mathlib.Tactic.Group

/-! # The Weil-fixed central action on product data -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Nonstandard Parameter Generic Data
open scoped Pointwise

universe u
variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W} {M : DualSubgroup L}
  {H : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ] {S : StandardLevi H Γ}

namespace LeviCenterChart
variable (c : LeviCenterChart M S) {t : LeviTwist S}

theorem image_fixed : S.fixed.map c.torus = M.fixedCenter := by
  ext z
  constructor
  · rintro ⟨v, hv, rfl⟩
    constructor
    · rw [← c.levi]
      exact ⟨v, hv.1, rfl⟩
    · apply Subgroup.mem_centralizer_iff.mpr
      rintro _ ⟨x, hx, rfl⟩
      have e := c.action x hx v hv.1
      rw [hv.2] at e
      exact mul_inv_eq_iff_eq_mul.mp e.symm
  · rintro ⟨hz, hc⟩
    rw [← c.levi] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    refine ⟨v, ⟨hv, ?_⟩, rfl⟩
    intro γ
    obtain ⟨w, rfl⟩ := c.surjective γ
    obtain ⟨x, hx, rfl⟩ := c.onto w
    apply c.injective
    rw [c.action x hx v hv]
    exact mul_inv_eq_iff_eq_mul.mpr (Subgroup.mem_centralizer_iff.mp hc _ ⟨x, hx, rfl⟩)

private theorem fixed_iff (ht : c.RespectsTwist t) (g : S.fixed) :
    g ∈ t.difference.ker ↔ c.torus g.val ∈ Subgroup.centralizer {L.twist} := by
  change g / t.action g = 1 ↔ _
  rw [div_eq_one, Subgroup.mem_centralizer_singleton_iff, eq_comm]
  conv_rhs => rw [eq_comm, ← mul_inv_eq_iff_eq_mul, ← ht, c.injective.eq_iff, Subtype.val_inj]

theorem image_joint (ht : c.RespectsTwist t) :
    t.difference.ker.map (c.torus.comp S.fixed.subtype) = M.jointCenter := by
  ext z
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨?_, (c.fixed_iff ht g).mp hg⟩
    rw [← c.image_fixed]
    exact ⟨_, g.property, rfl⟩
  · rintro ⟨hz, hc⟩
    rw [← c.image_fixed] at hz
    obtain ⟨v, hv, rfl⟩ := hz
    exact ⟨⟨v, hv⟩, (c.fixed_iff ht _).mpr hc, rfl⟩

private theorem ambient_iff (v : S.fixed) :
    c.torus v.val ∈ center L.toMatrixLGroup ↔
      v ∈ (LocalDuality.pinnedFixedCentre H S.ρ).comap S.fixed.subtype := by
  rw [← c.ambient]
  constructor
  · rintro ⟨z, hz, e⟩
    rw [c.injective e] at hz
    exact ⟨hz, v.property.2⟩
  · intro h
    exact ⟨v.val, h.1, rfl⟩

private theorem class_iff (t : LeviTwist S) (x y : S.fixed) :
    t.parameterClass x = t.parameterClass y ↔
      ∃ g : S.fixed, t.difference g * x * y⁻¹ ∈
        (LocalDuality.pinnedFixedCentre H S.ρ).comap S.fixed.subtype := by
  let Z := (LocalDuality.pinnedFixedCentre H S.ρ).comap S.fixed.subtype
  change (x : S.fixed ⧸ (Z ⊔ t.difference.range)) = ↑y ↔ _
  rw [QuotientGroup.eq, Subgroup.mem_sup]
  constructor
  · rintro ⟨z, hz, _, ⟨g, rfl⟩, he⟩
    have hy : y = z * (t.difference g * x) := by
      rw [← mul_assoc, he, mul_comm (x⁻¹ * y), mul_inv_cancel_left]
    refine ⟨g, ?_⟩
    rw [hy, mul_inv_rev, mul_inv_cancel_left]
    exact Z.inv_mem hz
  · rintro ⟨g, hg⟩
    refine ⟨_, Z.inv_mem hg, _, ⟨g, rfl⟩, ?_⟩
    rw [mul_comm x⁻¹ y]
    group

private theorem commute_s (ht : c.RespectsTwist t) {s : ComplexGL L.n}
    (hs : s * L.twist⁻¹ ∈ M.model.dual) (g : S.fixed) :
    s * c.torus g.val * s⁻¹ = c.torus (t.action g).val := by
  have hm : c.torus (t.action g).val ∈ M.fixedCenter := by
    rw [← c.image_fixed]
    exact ⟨_, (t.action g).property, rfl⟩
  have hc := Subgroup.mem_centralizer_iff.mp hm.1.2 _ hs
  calc
    _ = s * L.twist⁻¹ * c.torus (t.action g).val * (s * L.twist⁻¹)⁻¹ := by
      rw [ht]; group
    _ = _ := mul_inv_eq_iff_eq_mul.mpr hc

private theorem translate_eq (ht : c.RespectsTwist t) {s : ComplexGL L.n}
    (hs : s * L.twist⁻¹ ∈ M.model.dual) (x y g : S.fixed) :
    c.torus g.val * (c.torus x.val * s) * (c.torus g.val)⁻¹ =
      c.torus (t.difference g * x * y⁻¹).val * (c.torus y.val * s) := by
  have e : t.difference g * x * y⁻¹ = g * x * (t.action g)⁻¹ * y⁻¹ := by
    change g / t.action g * x * y⁻¹ = _
    rw [div_eq_mul_inv, mul_assoc g _ x, mul_comm _ x, ← mul_assoc]
  rw [e]
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, ← c.commute_s ht hs g]
  group

end LeviCenterChart

namespace CentralEquivalence

private theorem component {A B : Set (ComplexGL L.n)} (ha : 1 ∈ A) (g : ComplexGL L.n)
    (h : Set.MapsTo (MulAut.conj g) A B) :
    Set.MapsTo (MulAut.conj g) (connectedComponentIn A 1) (connectedComponentIn B 1) := by
  have hcont : Continuous (MulAut.conj g) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have h' := hcont.continuousOn.mapsTo_connectedComponentIn ha
  rw [map_one] at h'
  exact fun _ hx => connectedComponentIn_mono 1 h.image_subset (h' hx)

private theorem centralizer {s r g z : ComplexGL L.n} (hg : g ∈ L.dual)
    (hz : z ∈ center L.toMatrixLGroup) (he : g * s * g⁻¹ = z * r) :
    Set.MapsTo (MulAut.conj g) {y | y ∈ L.dual ∧ s * y = y * s}
      {y | y ∈ L.dual ∧ r * y = y * r} := by
  rintro y ⟨hy, hc⟩
  have hy' : MulAut.conj g y ∈ L.dual :=
    L.dual.mul_mem (L.dual.mul_mem hg hy) (L.dual.inv_mem hg)
  have e := congrArg (MulAut.conj g) hc
  change MulAut.conj g s = _ at he
  rw [map_mul, map_mul, he, mul_assoc z, ← mul_assoc (MulAut.conj g y),
    Subgroup.mem_centralizer_iff.mp hz.2 _ hy', mul_assoc] at e
  exact ⟨hy', mul_left_cancel e⟩

variable [TopologicalSpace W] {a : W → ComplexGL L.n}
  {E F : EndoscopicDatum L a} {D : EndoscopicDatum M.model a}
  {g z : ComplexGL L.n}

private theorem conj_product (he : (E.group : Set _) = dualProduct L E.s D.group)
    (hf : (F.group : Set _) = dualProduct L F.s D.group) (hg : g ∈ M.fixedCenter)
    (hz : z ∈ center L.toMatrixLGroup) (h : g * E.s * g⁻¹ = z * F.s)
    {x : ComplexGL L.n × W} (hx : x ∈ E.group) :
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W g) • x ∈ F.group := by
  have h1 : (1 : ComplexGL L.n) ∈ {y | y ∈ L.dual ∧ E.s * y = y * E.s} :=
    ⟨L.dual.one_mem, by simp⟩
  change x ∈ (E.group : Set _) at hx
  rw [he] at hx
  obtain ⟨y, hy, m, hm, rfl⟩ := hx
  have hy' := component (L := L) h1 g (centralizer (M.le hg.1.1) hz h) hy
  have hc : m.1 * g = g * m.1 :=
    Subgroup.mem_centralizer_iff.mp hg.2 _ ⟨m, D.le hm, rfl⟩
  change _ ∈ (F.group : Set (ComplexGL L.n × W))
  rw [hf]
  refine ⟨_, hy', m, hm, ?_⟩
  rw [ConjAct.toConjAct_smul]
  apply Prod.ext
  · change g * (y * m.1) * g⁻¹ = g * y * g⁻¹ * m.1
    have e : m.1 * g⁻¹ = g⁻¹ * m.1 := (show Commute m.1 g from hc).inv_right.eq
    rw [mul_assoc, mul_assoc y, e, ← mul_assoc, ← mul_assoc]
  · simp

private theorem equivalence (he : (E.group : Set _) = dualProduct L E.s D.group)
    (hf : (F.group : Set _) = dualProduct L F.s D.group) (hg : g ∈ M.fixedCenter) :
    E.IsEquivalence F g ↔ ∃ z ∈ center L.toMatrixLGroup, g * E.s * g⁻¹ = z * F.s := by
  refine ⟨fun h => h.2.2, fun h => ⟨M.le hg.1.1, ?_, h⟩⟩
  obtain ⟨z, hz, h⟩ := h
  have h' : g⁻¹ * F.s * g⁻¹⁻¹ = z⁻¹ * E.s := by
    have e : g⁻¹ * z = z * g⁻¹ :=
      Subgroup.mem_centralizer_iff.mp hz.2 _ (L.dual.inv_mem (M.le hg.1.1))
    apply mul_left_cancel (a := z)
    rw [← mul_assoc, ← mul_assoc, ← e, mul_assoc g⁻¹ z, ← h]
    group
  ext x
  rw [Subgroup.mem_smul_pointwise_iff_exists]
  constructor
  · rintro ⟨m, hm, rfl⟩
    exact conj_product he hf hg hz h hm
  · intro hx
    refine ⟨_, conj_product hf he (M.fixedCenter.inv_mem hg) ((center _).inv_mem hz) h' hx, ?_⟩
    rw [map_inv, map_inv, smul_inv_smul]

private def fixedSet (E : EndoscopicDatum L a) : Set (ComplexGL L.n) :=
  {y | y ∈ E.dual ∧ ∀ x ∈ E.group,
    MonoidHom.inl (ComplexGL L.n) W y * x = x * MonoidHom.inl (ComplexGL L.n) W y}

private theorem elliptic (hg : g ∈ L.dual)
    (he : ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W g) • E.group = F.group)
    (hf : F.IsElliptic) : E.IsElliptic := by
  have h1 : 1 ∈ fixedSet E := ⟨E.dual.one_mem, fun x _ => by rw [map_one, one_mul, mul_one]⟩
  have h : Set.MapsTo (MulAut.conj g) (fixedSet E) (fixedSet F) := by
    rintro y ⟨hy, hc⟩
    constructor
    · change MonoidHom.inl (ComplexGL L.n) W (g * y * g⁻¹) ∈ F.group
      rw [← he, map_mul, map_mul, map_inv, ← ConjAct.toConjAct_smul]
      exact Subgroup.smul_mem_pointwise_smul _ _ _ hy
    · intro x hx
      rw [← he, Subgroup.mem_smul_pointwise_iff_exists] at hx
      obtain ⟨m, hm, rfl⟩ := hx
      rw [MulAut.conj_apply, map_mul, map_mul, map_inv, ← ConjAct.toConjAct_smul,
        ← smul_mul', ← smul_mul', hc m hm]
  intro y hy
  have hz : MulAut.conj g y ∈ center L.toMatrixLGroup := hf (component (L := L) h1 g h hy)
  have e := Subgroup.mem_centralizer_iff.mp hz.2 _ hg
  have e' : MulAut.conj g y = y := by
    change g * (g * y * g⁻¹) = g * y * g⁻¹ * g at e
    apply mul_left_cancel (a := g)
    rw [MulAut.conj_apply, e, inv_mul_cancel_right]
  rwa [← e']

private theorem elliptic_iff (h : E.IsEquivalence F g) : E.IsElliptic ↔ F.IsElliptic := by
  refine ⟨elliptic (L.dual.inv_mem h.1) ?_, elliptic h.1 h.2.1⟩
  rw [← h.2.1, map_inv, map_inv, inv_smul_smul]

end CentralEquivalence

open CentralEquivalence

theorem centralEquivalence : CentralEquivalenceStatement.{u} := by
  intro W _ _ L M H Γ _ S c t ht
  refine ⟨c.image_fixed, c.image_joint ht, ?_⟩
  intro a D s hs x y E F hx hy he hf
  have equiv := fun g (hg : g ∈ M.fixedCenter) => equivalence he hf hg
  have char (g : S.fixed) : E.IsEquivalence F (c.torus g.val) ↔
      t.difference g * x * y⁻¹ ∈ (LocalDuality.pinnedFixedCentre H S.ρ).comap S.fixed.subtype := by
    have hg : c.torus g.val ∈ M.fixedCenter := by
      rw [← c.image_fixed]
      exact ⟨_, g.property, rfl⟩
    rw [equiv _ hg, ← c.ambient_iff, hx, hy, c.translate_eq ht hs x y g]
    constructor
    · rintro ⟨z, hz, e⟩
      rwa [mul_right_cancel e]
    · intro h
      exact ⟨_, h, rfl⟩
  have h : t.parameterClass x = t.parameterClass y ↔
      ∃ g ∈ M.fixedCenter, E.IsEquivalence F g := by
    rw [LeviCenterChart.class_iff, ← c.image_fixed]
    constructor
    · rintro ⟨g, hg⟩
      exact ⟨_, ⟨_, g.property, rfl⟩, (char g).mpr hg⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, heq⟩
      exact ⟨⟨v, hv⟩, (char _).mp heq⟩
  refine ⟨h, equiv, ?_⟩
  intro hxy
  obtain ⟨_, _, hg⟩ := h.mp hxy
  exact elliptic_iff hg

end Langlands.Endoscopy.MW
