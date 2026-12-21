import Langlands.Endoscopy.Data.Localization

/-! # Equivalences and outer automorphisms under localization -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Data

open Generic Parameter
open scoped Pointwise
universe u v t

variable {W : Type u} [Group W] {V : Type v} [Group V]

private theorem conj_comap (n : ℕ) (f : V →* W) (x : ComplexGL n)
    (H : Subgroup (ComplexGL n × W)) :
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) V x) • H.comap (overWeilMap n f) =
      (ConjAct.toConjAct (MonoidHom.inl (ComplexGL n) W x) • H).comap (overWeilMap n f) := by
  have hx : overWeilMap n f (MonoidHom.inl (ComplexGL n) V x) =
      MonoidHom.inl (ComplexGL n) W x := Prod.ext rfl (map_one f)
  ext g
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, Subgroup.mem_comap, Subgroup.mem_comap,
    Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
  simp only [← map_inv ConjAct.toConjAct, ConjAct.toConjAct_smul, map_mul,
    map_inv (overWeilMap n f), hx]

namespace GlobalEndoscopicDatum

variable [TopologicalSpace W] {ι : Type t} {Wv : ι → Type v}
  [∀ i, Group (Wv i)] [∀ i, TopologicalSpace (Wv i)]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {f : ∀ i, Wv i →ₜ* W}
  {D E F : GlobalEndoscopicDatum L a f} {x y : ComplexGL L.n}

/-- Equivalence of global data permits distinct actual cocycles in the prescribed
local classes. The same matrix must conjugate the entire global subgroup. -/
def IsEquivalence (D E : GlobalEndoscopicDatum L a f) (x : ComplexGL L.n) : Prop :=
  x ∈ L.dual ∧
  ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.n) W x) • D.datum.group = E.datum.group ∧
  ∃ z ∈ center L.toMatrixLGroup, x * D.datum.s * x⁻¹ = z * E.datum.s

theorem isEquivalence_self : D.IsEquivalence D x ↔ x ∈ D.datum.aut := Iff.rfl

theorem IsEquivalence.refl (D : GlobalEndoscopicDatum L a f) : D.IsEquivalence D 1 :=
  D.datum.aut.one_mem

theorem IsEquivalence.symm (h : D.IsEquivalence E x) : E.IsEquivalence D x⁻¹ := by
  obtain ⟨hx, hxG, z, hz, hs⟩ := h
  refine ⟨L.dual.inv_mem hx, ?_, z⁻¹, (center L.toMatrixLGroup).inv_mem hz, ?_⟩
  · rw [map_inv, map_inv, inv_smul_eq_iff, hxG]
  · have hc : x⁻¹ * z = z * x⁻¹ :=
      Subgroup.mem_centralizer_iff.mp hz.2 x⁻¹ (L.dual.inv_mem hx)
    calc x⁻¹ * E.datum.s * x⁻¹⁻¹ = z⁻¹ * (z * x⁻¹ * E.datum.s * x) := by group
      _ = z⁻¹ * (x⁻¹ * (z * E.datum.s) * x) := by rw [← hc]; group
      _ = z⁻¹ * D.datum.s := by rw [← hs]; group

theorem IsEquivalence.trans (h : D.IsEquivalence E x) (k : E.IsEquivalence F y) :
    D.IsEquivalence F (y * x) := by
  obtain ⟨hx, hxG, z, hz, hs⟩ := h
  obtain ⟨hy, hyG, w, hw, ht⟩ := k
  refine ⟨L.dual.mul_mem hy hx, ?_, z * w, (center L.toMatrixLGroup).mul_mem hz hw, ?_⟩
  · rw [map_mul, map_mul, mul_smul, hxG, hyG]
  · have hc : y * z = z * y := Subgroup.mem_centralizer_iff.mp hz.2 y hy
    calc y * x * D.datum.s * (y * x)⁻¹ = y * (x * D.datum.s * x⁻¹) * y⁻¹ := by group
      _ = y * z * E.datum.s * y⁻¹ := by rw [hs]; group
      _ = z * (y * E.datum.s * y⁻¹) := by rw [hc]; group
      _ = z * w * F.datum.s := by rw [ht]; group

/-- The relation used to take isomorphism classes of global dual data. -/
def Equivalent (D E : GlobalEndoscopicDatum L a f) : Prop := ∃ x, D.IsEquivalence E x

/-- Global equivalence before imposing ellipticity or relevance. -/
def equivalenceSetoid (L : TwistedMatrixLGroup W) (a : W → ComplexGL L.n)
    (f : ∀ i, Wv i →ₜ* W) : Setoid (GlobalEndoscopicDatum L a f) where
  r := Equivalent
  iseqv := ⟨fun D => ⟨1, .refl D⟩, fun ⟨x, h⟩ => ⟨x⁻¹, h.symm⟩,
    fun ⟨x, h⟩ ⟨y, k⟩ => ⟨y * x, h.trans k⟩⟩

theorem IsEquivalence.localize (h : D.IsEquivalence E x) (i : ι) :
    (D.localize i).IsEquivalence (E.localize i) x := by
  obtain ⟨hx, hxG, z, hz, hs⟩ := h
  refine ⟨?_, ?_, z, ?_, hs⟩
  · change x ∈ (L.toMatrixLGroup.weilPullback (f i).toMonoidHom).dual
    rwa [dual_weilPullback]
  · exact (conj_comap L.n (f i).toMonoidHom x D.datum.group).trans
      (congrArg (Subgroup.comap (overWeilMap L.n (f i).toMonoidHom)) hxG)
  · change z ∈ center (L.toMatrixLGroup.weilPullback (f i).toMonoidHom)
    rwa [center_weilPullback]

theorem Equivalent.localize (h : D.Equivalent E) (i : ι) :
    (D.localize i).Equivalent (E.localize i) := by
  obtain ⟨x, hx⟩ := h
  exact ⟨x, hx.localize i⟩

variable (D) (i : ι)

theorem aut_le_localize : D.datum.aut ≤ (D.localize i).aut :=
  fun _ hx => (isEquivalence_self.mpr hx).localize i

/-- The same conjugating matrix acts on the local datum. -/
def localizeAut : D.datum.aut →* (D.localize i).aut :=
  Subgroup.inclusion (D.aut_le_localize i)

theorem comap_outKernel :
    ((D.localize i).outKernel.subgroupOf (D.localize i).aut).comap (D.localizeAut i) =
      D.datum.outKernel.subgroupOf D.datum.aut := by
  ext x
  change (x.val ∈ (D.localize i).aut ∧ ∃ h ∈ (D.localize i).dual,
    ∀ y ∈ (D.localize i).dual, x.val * y * x.val⁻¹ = h * y * h⁻¹) ↔
    (x.val ∈ D.datum.aut ∧ ∃ h ∈ D.datum.dual,
    ∀ y ∈ D.datum.dual, x.val * y * x.val⁻¹ = h * y * h⁻¹)
  rw [D.localize_dual, and_iff_right (D.aut_le_localize i x.property), and_iff_right x.property]

/-- Localization on the group of outer automorphisms of an endoscopic datum. -/
def localizeOut : D.datum.Out →* (D.localize i).Out :=
  QuotientGroup.map _ _ (D.localizeAut i) (D.comap_outKernel i).ge

theorem localizeOut_mk (x : D.datum.aut) :
    D.localizeOut i (QuotientGroup.mk x) = QuotientGroup.mk (D.localizeAut i x) := rfl

theorem localizeOut_injective : Function.Injective (D.localizeOut i) := by
  rw [← MonoidHom.ker_eq_bot_iff, localizeOut, QuotientGroup.ker_map, D.comap_outKernel,
    Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']

end GlobalEndoscopicDatum
end Langlands.Endoscopy.Data
