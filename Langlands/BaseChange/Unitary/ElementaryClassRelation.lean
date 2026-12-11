import Langlands.BaseChange.Unitary.SimilitudeTwistedConjugateNorm
import Langlands.BaseChange.Unitary.ElementaryLeviCharts
import Langlands.TraceFormula.SingleOrbitGeometricTrace

/-! # Corresponding classes of the ordinary and twisted elementary sets -/

noncomputable section

open Langlands.Shimura (CompactOpenLevel)
open Langlands.TraceFormula

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} {C : SimilitudeModel S n}

/-- Stable conjugacy passes to ordinary conjugates. -/
theorem isStablyConjugate_of_isTwistedConjugate {γ x y : C.G} (h : C.IsStablyConjugate γ x)
    (hxy : IsTwistedConjugate ⊤ (MonoidHom.id C.G) x y) : C.IsStablyConjugate γ y := by
  obtain ⟨hν, h, hh⟩ := h
  obtain ⟨g, -, rfl⟩ := hxy
  refine ⟨?_, (C.matrixUnit g)⁻¹ * h, ?_⟩
  · rw [hν, MonoidHom.id_apply, map_mul, map_mul, map_inv, inv_mul_cancel_comm]
  · rw [MulAut.conj_apply, MonoidHom.id_apply, map_mul, map_mul, map_inv, ← hh, MulAut.conj_apply]
    group

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

variable {D}

/-- Being a norm of `γ` passes to twisted conjugates. -/
theorem isNormOf_of_isTwistedConjugate {γ : D.base.G} {δ δ' : D.upper.G} (h : D.IsNormOf γ δ)
    (hδ : IsTwistedConjugate ⊤ D.action.toMonoidHom δ δ') : D.IsNormOf γ δ' := by
  obtain ⟨hν, h, hh⟩ := h
  obtain ⟨y, -, rfl⟩ := hδ
  have hN := D.norm_twistedConj y δ
  change D.IsNormOf γ (y⁻¹ * δ * D.action y)
  have : Nontrivial D.extension.L :=
    Module.finrank_pos_iff.mp (D.cyclic.2.1.symm ▸ D.cyclic.pos)
  refine ⟨?_, (D.upper.matrixUnit y)⁻¹ * h, ?_⟩
  · apply Units.map_injective (f := (algebraMap F D.extension.L).toMonoidHom)
      (algebraMap F D.extension.L).injective
    rw [← D.norm_multiplier, hN, map_mul, map_mul, map_inv, inv_mul_cancel_comm,
      D.norm_multiplier, ← hν]
  · rw [hN, MulAut.conj_apply, map_mul, map_mul, map_inv, ← hh, MulAut.conj_apply]
    group

end UnramifiedSimilitudeDatum

section ElementarySupport

variable {G : Type*} [Group G] [TopologicalSpace G]

theorem elementarySupport_saturated (K : CompactOpenLevel G) (M : Subgroup G) (t : G)
    (σ : MulAut G) (θ : G →* G) (hθ : ∀ g, θ g = σ g) :
    ∀ k ∈ K.subgroup, ∀ s ∈ elementarySupport K M t σ, k⁻¹ * s * θ k ∈ elementarySupport K M t σ := by
  rintro k hk s ⟨k', hk', m, hm, rfl⟩
  exact ⟨k' * k, K.subgroup.mul_mem hk' hk, m, hm, by rw [hθ, map_mul]; group⟩

/-- A twisted conjugate in the elementary support is twisted conjugate to some `m t`. -/
theorem exists_isTwistedConjugate_of_mem_elementarySupport {K : CompactOpenLevel G}
    {M : Subgroup G} {t : G} {σ : MulAut G} {θ : G →* G} (hθ : ∀ g, θ g = σ g) {x y : G}
    (hy : twistedConj θ y x ∈ elementarySupport K M t σ) :
    ∃ m ∈ K.subgroup ⊓ M, IsTwistedConjugate ⊤ θ x (m * t) := by
  obtain ⟨k, -, m, hm, he⟩ := hy
  rw [twistedConj_apply] at he
  refine ⟨m, hm, y * k⁻¹, Subgroup.mem_top _, ?_⟩
  have hx : x = y * (k⁻¹ * m * t * σ k) * (θ y)⁻¹ := by
    rw [← he]
    group
  rw [hx, map_mul, map_inv, hθ k]
  group

theorem mem_elementarySupport {K : CompactOpenLevel G} {M : Subgroup G} {t : G} {σ : MulAut G}
    {m : G} (hm : m ∈ K.subgroup ⊓ M) : m * t ∈ elementarySupport K M t σ :=
  ⟨1, K.subgroup.one_mem, m, hm, by simp⟩

end ElementarySupport

namespace ElementaryLeviLevel

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] {D : UnramifiedSimilitudeDatum F n}
  {p : SimilitudeElementaryParameter D}
  {KF : CompactOpenLevel D.base.G} {KL : CompactOpenLevel D.upper.G}
  {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
  (L : ElementaryLeviLevel (A := A) p KF KL)

theorem fixedF_mem_K {m₀ : p.leviF} (h : (m₀ : D.base.G) ∈ KF.subgroup) :
    L.fixedF m₀ ∈ L.level.K := by
  have hm : m₀ ∈ KF.subgroup.comap p.leviF.subtype := h
  rw [← L.base_level] at hm
  exact hm

theorem mem_KF_of_fixedF {m₀ : p.leviF} (h : L.fixedF m₀ ∈ L.level.K) :
    (m₀ : D.base.G) ∈ KF.subgroup := by
  have hm : m₀ ∈ L.level.K.comap L.fixedF.toMonoidHom := h
  rw [L.base_level] at hm
  exact hm

theorem fixedL_mem_KE {m₁ : p.leviL} (h : (m₁ : D.upper.G) ∈ KL.subgroup) :
    L.fixedL m₁ ∈ L.level.KE := by
  have hm : m₁ ∈ KL.subgroup.comap p.leviL.subtype := h
  rw [← L.upper_level] at hm
  exact hm

theorem mem_KL_of_fixedL {m₁ : p.leviL} (h : L.fixedL m₁ ∈ L.level.KE) :
    (m₁ : D.upper.G) ∈ KL.subgroup := by
  have hm : m₁ ∈ L.level.KE.comap L.fixedL.toMonoidHom := h
  rw [L.upper_level] at hm
  exact hm

/-- Labesse's Lemma 1 read in the fixed-point group. -/
theorem isTwistedConjugate_fixedF_of {m₀ m₀' : p.leviF} (hm₀ : (m₀ : D.base.G) ∈ KF.subgroup)
    (hm₀' : (m₀' : D.base.G) ∈ KF.subgroup)
    (h : IsTwistedConjugate ⊤ (MonoidHom.id D.base.G) (m₀.val * p.base.t.val)
      (m₀'.val * p.base.t.val)) :
    IsTwistedConjugate ⊤ (MonoidHom.id L.level.G) (L.fixedF m₀) (L.fixedF m₀') := by
  obtain ⟨y, -, hy⟩ := h
  have hyM : y ∈ p.leviF := p.leviDescent_base KF y m₀ m₀' ⟨hm₀, m₀.2⟩ ⟨hm₀', m₀'.2⟩ hy
  have hc := p.commute_base y hyM
  rw [MonoidHom.id_apply] at hy
  have hm : (⟨y, hyM⟩ : p.leviF)⁻¹ * m₀ * ⟨y, hyM⟩ = m₀' := by
    apply Subtype.ext
    change y⁻¹ * m₀.val * y = m₀'.val
    apply mul_right_cancel (b := p.base.t.val)
    rw [← hy, mul_assoc (y⁻¹ * m₀.val) y, hc]
    group
  refine ⟨L.fixedF ⟨y, hyM⟩, Subgroup.mem_top _, ?_⟩
  rw [← hm, map_mul, map_mul, map_inv]
  rfl

theorem isTwistedConjugate_mul_of_fixedF {m₀ m₀' : p.leviF}
    (h : IsTwistedConjugate ⊤ (MonoidHom.id L.level.G) (L.fixedF m₀) (L.fixedF m₀')) :
    IsTwistedConjugate ⊤ (MonoidHom.id D.base.G) (m₀.val * p.base.t.val)
      (m₀'.val * p.base.t.val) := by
  obtain ⟨g, -, hg⟩ := h
  obtain ⟨y, rfl⟩ := L.fixedF.surjective g
  have hm : y⁻¹ * m₀ * y = m₀' := by
    apply L.fixedF.injective
    rw [map_mul, map_mul, map_inv]
    exact hg
  have hm' : y.val⁻¹ * m₀.val * y.val = m₀'.val := congrArg Subtype.val hm
  have hc := p.commute_base y.val y.property
  refine ⟨y.val, Subgroup.mem_top _, ?_⟩
  rw [MonoidHom.id_apply, ← hm', mul_assoc (y.val⁻¹ * m₀.val) y.val, hc]
  group

set_option maxHeartbeats 1000000 in
/-- Labesse's Lemma 2 read in the twisted fixed-point group. -/
theorem isTwistedConjugate_fixedL_of {m₁ m₁' : p.leviL} (hm₁ : (m₁ : D.upper.G) ∈ KL.subgroup)
    (hm₁' : (m₁' : D.upper.G) ∈ KL.subgroup)
    (h : IsTwistedConjugate ⊤ D.action.toMonoidHom (m₁.val * p.upper.t.val)
      (m₁'.val * p.upper.t.val)) :
    IsTwistedConjugate ⊤ (L.level.theta L.twist).toMonoidHom (L.fixedL m₁) (L.fixedL m₁') := by
  obtain ⟨y, -, hy⟩ := h
  have hyM : y ∈ p.leviL := L.leviDescent_upper y m₁ m₁' ⟨hm₁, m₁.2⟩ ⟨hm₁', m₁'.2⟩ hy
  have hc := p.commute_upper (D.action y) (L.action_mem_leviL y hyM)
  change y⁻¹ * (m₁.val * p.upper.t.val) * D.action y = m₁'.val * p.upper.t.val at hy
  have hm : (⟨y, hyM⟩ : p.leviL)⁻¹ * m₁ * L.leviAction ⟨y, hyM⟩ = m₁' := by
    apply Subtype.ext
    change y⁻¹ * m₁.val * D.action y = m₁'.val
    apply mul_right_cancel (b := p.upper.t.val)
    rw [← hy, mul_assoc (y⁻¹ * m₁.val) (D.action y), hc]
    group
  refine ⟨L.fixedL ⟨y, hyM⟩, Subgroup.mem_top _, ?_⟩
  rw [← hm, map_mul, map_mul, map_inv, L.fixedL_leviAction]
  rfl

set_option maxHeartbeats 1000000 in
theorem isTwistedConjugate_mul_of_fixedL {m₁ m₁' : p.leviL}
    (h : IsTwistedConjugate ⊤ (L.level.theta L.twist).toMonoidHom (L.fixedL m₁)
      (L.fixedL m₁')) :
    IsTwistedConjugate ⊤ D.action.toMonoidHom (m₁.val * p.upper.t.val)
      (m₁'.val * p.upper.t.val) := by
  obtain ⟨g, -, hg⟩ := h
  obtain ⟨y, rfl⟩ := L.fixedL.surjective g
  have hm : y⁻¹ * m₁ * L.leviAction y = m₁' := by
    apply L.fixedL.injective
    rw [map_mul, map_mul, map_inv, L.fixedL_leviAction]
    exact hg
  have hm' : y.val⁻¹ * m₁.val * D.action y.val = m₁'.val := Subtype.ext_iff.mp hm
  have hc := p.commute_upper (D.action y.val) (L.action_mem_leviL y.val y.property)
  refine ⟨y.val, Subgroup.mem_top _, ?_⟩
  change y.val⁻¹ * (m₁.val * p.upper.t.val) * D.action y.val = m₁'.val * p.upper.t.val
  rw [← hm', mul_assoc (y.val⁻¹ * m₁.val) (D.action y.val), hc]
  group

/-- Integral Levi components of elements `m₀ t` and `m₁ u` of the two elementary sets
corresponding under Kottwitz's relation. -/
def ElementaryCorrespond (m₀ : p.leviF) (m₁ : p.leviL) : Prop :=
  (m₀ : D.base.G) ∈ KF.subgroup ∧ (m₁ : D.upper.G) ∈ KL.subgroup ∧
    L.level.corresponds L.twist (L.fixedF m₀) (L.fixedL m₁)

/-- Every integral ordinary Levi component has a corresponding integral twisted one. -/
theorem exists_correspond_of_base {m₀ : p.leviF} (hm₀ : (m₀ : D.base.G) ∈ KF.subgroup) :
    ∃ m₁, L.ElementaryCorrespond m₀ m₁ := by
  have KS := kottwitzFixedPointCorrespondence L.level L.twist
  have hK := L.fixedF_mem_K hm₀
  have hne : Nonempty (L.level.ordinaryFixedCosets (L.fixedF m₀)) :=
    ⟨⟨QuotientGroup.mk 1, 1, rfl, by rw [twistedConj_one]; exact hK⟩⟩
  obtain ⟨δ₀, c, hc⟩ := KS.2.2.1.1 _ hne
  obtain ⟨e, -⟩ := (KS.1 _ _ c hc).2
  obtain ⟨y, -, hy⟩ := (e hne.some).property
  obtain ⟨m₁, hm₁⟩ := L.fixedL.surjective (twistedConj (L.level.theta L.twist).toMonoidHom y δ₀)
  refine ⟨m₁, hm₀, L.mem_KL_of_fixedL (by rw [hm₁]; exact hy), ?_⟩
  rw [hm₁]
  exact (KS.2.1.2.2.2 _ _ y).mpr ⟨c, hc⟩

/-- Every integral twisted Levi component has a corresponding integral ordinary one. -/
theorem exists_correspond_of_upper {m₁ : p.leviL} (hm₁ : (m₁ : D.upper.G) ∈ KL.subgroup) :
    ∃ m₀, L.ElementaryCorrespond m₀ m₁ := by
  have KS := kottwitzFixedPointCorrespondence L.level L.twist
  have hK := L.fixedL_mem_KE hm₁
  have hne : Nonempty (L.level.twistedCosets L.twist (L.fixedL m₁)) :=
    ⟨⟨QuotientGroup.mk 1, 1, rfl, by rw [twistedConj_one]; exact hK⟩⟩
  obtain ⟨γ₀, c, hc⟩ := KS.2.2.1.2 _ hne
  obtain ⟨e, -⟩ := (KS.1 _ _ c hc).2
  obtain ⟨y, -, hy⟩ := (e.symm hne.some).property
  obtain ⟨m₀, hm₀⟩ := L.fixedF.surjective (twistedConj (MonoidHom.id L.level.G) y γ₀)
  refine ⟨m₀, L.mem_KF_of_fixedF (by rw [hm₀]; exact hy), hm₁, ?_⟩
  rw [hm₀]
  exact (KS.2.1.2.2.1 _ _ y).mpr ⟨c, hc⟩

/-- Corresponding pairs are conjugate on one side exactly when they are twisted conjugate on
the other. -/
theorem isTwistedConjugate_iff {m₀ m₀' : p.leviF} {m₁ m₁' : p.leviL}
    (h : L.ElementaryCorrespond m₀ m₁) (h' : L.ElementaryCorrespond m₀' m₁') :
    IsTwistedConjugate ⊤ (MonoidHom.id D.base.G) (m₀.val * p.base.t.val)
        (m₀'.val * p.base.t.val) ↔
      IsTwistedConjugate ⊤ D.action.toMonoidHom (m₁.val * p.upper.t.val)
        (m₁'.val * p.upper.t.val) := by
  have KS := kottwitzFixedPointCorrespondence L.level L.twist
  constructor
  · intro hF
    obtain ⟨g, -, hg⟩ := L.isTwistedConjugate_fixedF_of h.1 h'.1 hF
    have h3 : L.level.corresponds L.twist (L.fixedF m₀) (L.fixedL m₁') := by
      rw [← KS.2.1.2.2.1 (L.fixedF m₀) (L.fixedL m₁') g, twistedConj_apply, hg]
      exact h'.2.2
    exact L.isTwistedConjugate_mul_of_fixedL (KS.2.1.1 _ _ _ h.2.2 h3)
  · intro hL
    obtain ⟨g, -, hg⟩ := L.isTwistedConjugate_fixedL_of h.2.1 h'.2.1 hL
    have h4 : L.level.corresponds L.twist (L.fixedF m₀') (L.fixedL m₁) := by
      rw [← KS.2.1.2.2.2 (L.fixedF m₀') (L.fixedL m₁) g, twistedConj_apply, hg]
      exact h'.2.2
    exact L.isTwistedConjugate_mul_of_fixedF (KS.2.1.2.1 _ _ _ h.2.2 h4)

/-- For regular `γ`, the norm condition on `m₁ u` is stable conjugacy to `m₀ t`. -/
theorem ElementaryCorrespond.isNormOf_iff {m₀ : p.leviF} {m₁ : p.leviL}
    (h : L.ElementaryCorrespond m₀ m₁) {γ : D.base.G} (hγ : D.base.IsRegularSemisimple γ) :
    D.IsNormOf γ (m₁.val * p.upper.t.val) ↔
      D.base.IsStablyConjugate γ (m₀.val * p.base.t.val) := by
  obtain ⟨c, hc⟩ := h.2.2
  exact L.isNormOf_iff_isStablyConjugate hc hγ

end ElementaryLeviLevel

end Langlands.BaseChange.Unitary
