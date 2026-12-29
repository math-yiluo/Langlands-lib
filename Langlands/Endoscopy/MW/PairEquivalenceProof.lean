import Langlands.Endoscopy.MW.PairEquivalence
import Mathlib.Tactic.Group

/-! # Conjugation and the dual Weyl image of pair automorphisms -/

noncomputable section
namespace Langlands.Endoscopy.MW
open Parameter Generic Data
open scoped Pointwise

universe u
variable {W : Type u} [Group W] {L : TwistedMatrixLGroup W}

namespace LeviPair
section Algebra
variable {G : Type*} [Group G] {x : G} {H K : Subgroup G}

private theorem conj_iff : ConjAct.toConjAct x • H = K ↔
    ∀ y : G, y ∈ H ↔ MulAut.conj x y ∈ K := by
  constructor
  · intro h y
    rw [← h, Subgroup.mem_smul_pointwise_iff_exists]
    constructor
    · exact fun hy => ⟨y, hy, rfl⟩
    · rintro ⟨z, hz, he⟩
      exact (MulAut.conj x).injective (show MulAut.conj x z = _ from he) ▸ hz
  · intro h
    ext y
    obtain ⟨z, rfl⟩ := (MulAut.conj x).surjective y
    rw [Subgroup.mem_smul_pointwise_iff_exists, ← h]
    constructor
    · rintro ⟨w, hw, he⟩
      exact (MulAut.conj x).injective (show MulAut.conj x w = _ from he) ▸ hw
    · exact fun hz => ⟨z, hz, rfl⟩

private theorem coset_iff (f : G ≃* G) (h : ∀ y, y ∈ H ↔ f y ∈ K)
    {a b : G} (ha : f a * b⁻¹ ∈ K) (y : G) : y * a⁻¹ ∈ H ↔ f y * b⁻¹ ∈ K := by
  rw [h, map_mul, map_inv, ← K.mul_mem_cancel_right ha (y := f y * (f a)⁻¹)]
  rw [show f y * (f a)⁻¹ * (f a * b⁻¹) = f y * b⁻¹ by group]

private theorem image_of_iff (f : G ≃* G) {A B : Set G} (h : ∀ y, y ∈ A ↔ f y ∈ B) :
    f '' A = B := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact (h z).mp hz
  · intro hy
    obtain ⟨z, rfl⟩ := f.surjective y
    exact ⟨z, (h z).mpr hy, rfl⟩

private theorem central_iff (f : G ≃* G) (h : ∀ y, y ∈ H ↔ f y ∈ K) (z : G) :
    z ∈ Subgroup.centralizer H ↔ f z ∈ Subgroup.centralizer K := by
  rw [Subgroup.mem_centralizer_iff, Subgroup.mem_centralizer_iff]
  constructor
  · intro hc y hy
    obtain ⟨v, rfl⟩ := f.surjective y
    rw [← map_mul, ← map_mul, hc v ((h v).mpr hy)]
  · intro hc y hy
    apply f.injective
    rw [map_mul, map_mul, hc _ ((h y).mp hy)]

end Algebra

variable [TopologicalSpace W] {a : W → ComplexGL L.n}
  {P Q R : LeviPair L a} {x y : ComplexGL L.n}

private theorem center_iff
    (h : ConjAct.toConjAct x • P.levi.model.dual = Q.levi.model.dual) (z : ComplexGL L.n) :
    z ∈ center P.levi.model.toMatrixLGroup ↔
      MulAut.conj x z ∈ center Q.levi.model.toMatrixLGroup := by
  exact and_congr ((conj_iff.mp h) z) (central_iff _ (conj_iff.mp h) z)

private theorem param_iff
    (h : ConjAct.toConjAct x • P.levi.model.dual = Q.levi.model.dual) :
    (∃ z ∈ center Q.levi.model.toMatrixLGroup, x * P.datum.s * x⁻¹ = z * Q.datum.s) ↔
      ∀ v, v ∈ P.parameterCoset ↔ MulAut.conj x v ∈ Q.parameterCoset := by
  constructor
  · rintro ⟨z, hz, he⟩
    have hm : MulAut.conj x P.datum.s * Q.datum.s⁻¹ ∈ center Q.levi.model.toMatrixLGroup := by
      rwa [MulAut.conj_apply, he, mul_inv_cancel_right]
    exact coset_iff _ (center_iff (P := P) (Q := Q) h) hm
  · intro hp
    have hm : P.datum.s ∈ P.parameterCoset := by
      change P.datum.s * P.datum.s⁻¹ ∈ center P.levi.model.toMatrixLGroup
      simp
    exact ⟨_, (hp _).mp hm, (inv_mul_cancel_right _ _).symm⟩

theorem mem_aut (P : LeviPair L a) (x : ComplexGL L.n) :
    x ∈ P.aut ↔ P.IsEquivalence P x := by
  constructor
  · rintro ⟨⟨⟨hx, hd⟩, hg⟩, hp⟩
    have he := conj_iff.mpr (Subgroup.mem_normalizer_iff.mp hd)
    exact ⟨hx, he, conj_iff.mpr (Subgroup.mem_normalizer_iff.mp hg), (param_iff he).mpr hp⟩
  · rintro ⟨hx, hd, hg, hp⟩
    exact ⟨⟨⟨hx, conj_iff.mp hd⟩, conj_iff.mp hg⟩, (param_iff hd).mp hp⟩

namespace IsEquivalence

theorem refl (P : LeviPair L a) : P.IsEquivalence P 1 :=
  (mem_aut P 1).mp P.aut.one_mem

theorem symm (h : P.IsEquivalence Q x) : Q.IsEquivalence P x⁻¹ := by
  have hd : ConjAct.toConjAct x⁻¹ • Q.levi.model.dual = P.levi.model.dual := by
    rw [map_inv, ← h.2.1, inv_smul_smul]
  refine ⟨L.dual.inv_mem h.1, hd, ?_, (param_iff hd).mpr ?_⟩
  · rw [map_inv, map_inv, ← h.2.2.1, inv_smul_smul]
  · intro v
    rw [(param_iff h.2.1).mp h.2.2.2, map_inv, MulAut.apply_inv_self]

theorem trans (h : P.IsEquivalence Q x) (k : Q.IsEquivalence R y) : P.IsEquivalence R (y * x) := by
  have hd : ConjAct.toConjAct (y * x) • P.levi.model.dual = R.levi.model.dual := by
    rw [map_mul, mul_smul, h.2.1, k.2.1]
  refine ⟨L.dual.mul_mem k.1 h.1, hd, ?_, (param_iff hd).mpr ?_⟩
  · rw [map_mul, map_mul, mul_smul, h.2.2.1, k.2.2.1]
  · intro v
    rw [(param_iff h.2.1).mp h.2.2.2, (param_iff k.2.1).mp k.2.2.2, map_mul]
    rfl

private theorem group_mem (h : P.IsEquivalence Q x) {v : ComplexGL L.n × W} (hv : v ∈ P.levi.group) :
    MulAut.conj (x, (1 : W)) v ∈ Q.levi.group := by
  obtain ⟨c, _, hc⟩ := P.datum.split
  obtain ⟨hm, he⟩ := hc v.2
  let g := (v * (c v.2)⁻¹).1
  have e : (g, (1 : W)) = v * (c v.2)⁻¹ := by apply Prod.ext; rfl; simp [he]
  have hg : g ∈ P.levi.model.dual := by
    change (g, (1 : W)) ∈ P.levi.group
    rw [e]
    exact P.levi.group.mul_mem hv (P.levi.group.inv_mem (P.datum.le hm))
  have hg' : MulAut.conj (x, (1 : W)) (g, (1 : W)) ∈ Q.levi.group := by
    have ht := (conj_iff.mp h.2.1 g).mp hg
    change (MulAut.conj x g, (1 : W)) ∈ Q.levi.group at ht
    simpa [MulAut.conj_apply, Prod.mk_mul_mk] using ht
  have hh := Q.levi.group.mul_mem hg' (Q.datum.le ((conj_iff.mp h.2.2.1 _).mp hm))
  change MulAut.conj (x, (1 : W)) (g, (1 : W)) * MulAut.conj (x, (1 : W)) (c v.2) ∈ Q.levi.group at hh
  rwa [← map_mul, e, inv_mul_cancel_right] at hh

theorem group_eq (h : P.IsEquivalence Q x) :
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • P.levi.group = Q.levi.group := by
  apply conj_iff.mpr
  intro v
  refine ⟨h.group_mem, fun hv => ?_⟩
  have hh := h.symm.group_mem hv
  change MulAut.conj (MonoidHom.inl (ComplexGL L.n) W x⁻¹)
    (MulAut.conj (MonoidHom.inl (ComplexGL L.n) W x) v) ∈ P.levi.group at hh
  rwa [map_inv, map_inv, MulAut.inv_apply_self] at hh

private theorem space_iff (P : LeviPair L a) (v : ComplexGL L.n × W) :
    v ∈ P.levi.space ↔ v * (P.datum.s, (1 : W))⁻¹ ∈ P.levi.group := by
  have h : (P.datum.s, (1 : W)) * (P.levi.twist, (1 : W))⁻¹ ∈ P.levi.group := by
    have hm : (P.datum.s * P.levi.twist⁻¹, (1 : W)) ∈ P.levi.group := P.datum.s_mem
    simpa [Prod.mk_mul_mk] using hm
  rw [← P.levi.group.mul_mem_cancel_right h (y := v * (P.datum.s, (1 : W))⁻¹),
    mul_assoc, inv_mul_cancel_left]
  rfl

theorem space_eq (h : P.IsEquivalence Q x) :
    MulAut.conj (x, (1 : W)) '' P.levi.space = Q.levi.space := by
  apply image_of_iff
  intro v
  rw [space_iff, space_iff]
  apply coset_iff (MulAut.conj (x, (1 : W))) (conj_iff.mp h.group_eq)
  obtain ⟨z, hz, e⟩ := h.2.2.2
  have hm : (z, (1 : W)) ∈ Q.levi.group := hz.1
  simpa [MulAut.conj_apply, Prod.mk_mul_mk, e] using hm

private def fixed (P : LeviPair L a) : Set (ComplexGL L.n) :=
  {g | g ∈ P.datum.dual ∧ ∀ d ∈ P.datum.group,
    MonoidHom.inl (ComplexGL L.n) W g * d = d * MonoidHom.inl (ComplexGL L.n) W g}

private theorem elliptic (h : P.IsEquivalence Q x) (hq : Q.datum.IsElliptic) :
    P.datum.IsElliptic := by
  have ho : 1 ∈ fixed P :=
    ⟨P.datum.dual.one_mem, fun y _ => by rw [map_one, one_mul, mul_one]⟩
  have hs : MulAut.conj x '' fixed P ⊆ fixed Q := by
    rintro _ ⟨g, ⟨hg, hc⟩, rfl⟩
    have he : MonoidHom.inl (ComplexGL L.n) W (MulAut.conj x g) =
        MulAut.conj (x, (1 : W)) (MonoidHom.inl (ComplexGL L.n) W g) := by
      rw [MulAut.conj_apply, MulAut.conj_apply, map_mul, map_mul, map_inv]
      rfl
    constructor
    · change MonoidHom.inl (ComplexGL L.n) W (MulAut.conj x g) ∈ Q.datum.group
      rw [he]
      exact (conj_iff.mp h.2.2.1 _).mp hg
    · intro d hd
      obtain ⟨v, rfl⟩ := (MulAut.conj (x, (1 : W))).surjective d
      have hv := (conj_iff.mp h.2.2.1 v).mpr hd
      rw [he, ← map_mul, ← map_mul, hc v hv]
  have ht : Continuous (MulAut.conj x) :=
    (continuous_const.mul continuous_id).mul continuous_const
  have hc := ht.continuousOn.mapsTo_connectedComponentIn ho
  rw [map_one] at hc
  intro g hg
  exact (center_iff (P := P) (Q := Q) h.2.1 g).mpr
    (hq (connectedComponentIn_mono 1 hs (hc hg)))

theorem elliptic_iff (h : P.IsEquivalence Q x) : P.datum.IsElliptic ↔ Q.datum.IsElliptic :=
  ⟨h.symm.elliptic, h.elliptic⟩

end IsEquivalence

theorem equivalence (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n) :
    Equivalence (LeviPair.Equivalent (L := L) (a := a)) := by
  constructor
  · intro P
    exact ⟨1, IsEquivalence.refl P⟩
  · rintro P Q ⟨x, h⟩
    exact ⟨x⁻¹, h.symm⟩
  · rintro P Q R ⟨x, h⟩ ⟨y, k⟩
    exact ⟨_, h.trans k⟩

theorem aut_inf (P : LeviPair L a) : P.aut ⊓ P.levi.model.dual = P.datum.aut := by
  ext x
  rw [Subgroup.mem_inf, mem_aut]
  constructor
  · rintro ⟨⟨_, _, hg, hs⟩, hx⟩
    exact ⟨hx, hg, hs⟩
  · rintro ⟨hx, hg, hs⟩
    have hn := Subgroup.le_normalizer hx
    exact ⟨⟨P.levi.le hx, conj_iff.mpr (Subgroup.mem_normalizer_iff.mp hn), hg, hs⟩, hx⟩

theorem aut_le (P : LeviPair L a) : P.aut ≤ P.levi.normalizer := by
  intro x hx
  have h := (mem_aut P x).mp hx
  exact ⟨h.1, Subgroup.mem_normalizer_iff_conj_image_eq.mpr h.space_eq⟩

end LeviPair

namespace LeviEmbedding
variable (M : LeviEmbedding L)

private theorem translate_iff {g : ComplexGL L.n × W} (hg : g ∈ M.space)
    (y : ComplexGL L.n × W) : y * g ∈ M.space ↔ y ∈ M.group := by
  change y * g * (M.twist, (1 : W))⁻¹ ∈ M.group ↔ _
  rw [mul_assoc]
  exact M.group.mul_mem_cancel_right hg

theorem dual_le_normalizer : M.model.dual ≤ M.normalizer := by
  intro x hx
  let z := (x, (1 : W))
  let t := (M.twist, (1 : W))
  have hz : z ∈ M.group := hx
  refine ⟨M.le hx, ?_⟩
  intro v
  change v * t⁻¹ ∈ M.group ↔ z * v * z⁻¹ * t⁻¹ ∈ M.group
  rw [show z * v * z⁻¹ * t⁻¹ = z * (v * t⁻¹) * (t * z⁻¹ * t⁻¹) by group,
    M.group.mul_mem_cancel_right (M.stable _ (M.group.inv_mem hz)), M.group.mul_mem_cancel_left hz]

theorem normal : (M.model.dual.subgroupOf M.normalizer).Normal := by
  apply Subgroup.normal_subgroupOf_of_le_normalizer
  intro x hx
  let z := (x, (1 : W))
  let t := (M.twist, (1 : W))
  have h : ∀ v, v ∈ M.space ↔ MulAut.conj z v ∈ M.space := hx.2
  have ht : t ∈ M.space := by change t * t⁻¹ ∈ M.group; simp
  rw [Subgroup.mem_normalizer_iff]
  intro y
  have e := h ((y, (1 : W)) * t)
  rw [M.translate_iff ht, map_mul, M.translate_iff ((h _).mp ht)] at e
  change (y, (1 : W)) ∈ M.group ↔ (x * y * x⁻¹, (1 : W)) ∈ M.group
  simpa [MulAut.conj_apply, z, Prod.mk_mul_mk] using e

end LeviEmbedding

theorem pairEquivalence : PairEquivalenceStatement.{u} := by
  intro W _ _ L a
  refine ⟨LeviPair.equivalence L a, ?_, ?_⟩
  · intro P Q x h
    exact ⟨h.symm, fun _ _ k => h.trans k, h.group_eq, h.space_eq, h.elliptic_iff⟩
  · intro P
    let hn := P.levi.normal
    refine ⟨P.mem_aut, P.aut_inf, P.levi.dual_le_normalizer, P.aut_le, hn, ?_⟩
    ext x
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
      QuotientGroup.eq_one_iff, ← P.aut_inf]
    change x.val ∈ P.levi.model.dual ↔ x.val ∈ P.aut ∧ x.val ∈ P.levi.model.dual
    exact (and_iff_right x.property).symm

end Langlands.Endoscopy.MW
