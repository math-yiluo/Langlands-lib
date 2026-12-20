import Langlands.Endoscopy.Tempered.BracketPhaseStatement

/-! # Conjugation, compact intertwiners and the half-lattice average -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Generic HarmonicAnalysis MeasureTheory
open Multiplicative

universe g y
namespace BracketChart

variable {G : Type g} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    {μ : Measure G} {C : CompactType μ} {a : G}
    {Y : Type y} [AddCommGroup Y] [TopologicalSpace Y]
    {e : OpenPartialHomeomorph Y G} {L M Z J : AddSubgroup Y}
    {b : Y →+ Y →+ Y} {α : AddChar Y ℂˣ} (h : BracketChart C a e L M Z J b α)

private def elt (x : Y) (hx : x ∈ L) : C.K :=
  ⟨MulAut.conj a (e x), (h.image _).2 ⟨x, hx, rfl⟩⟩

include h

private theorem coordinates (k : C.K) : ∃ x, ∃ hx : x ∈ L, k = h.elt x hx := by
  obtain ⟨g, hg⟩ := (MulAut.conj a).surjective k.val
  have hm : MulAut.conj a g ∈ C.K := hg.symm ▸ k.property
  obtain ⟨x, hx, rfl⟩ := (h.image g).1 hm
  exact ⟨x, hx, Subtype.ext hg.symm⟩

private theorem eq_of_error {x y : Y} (he : x - y ∈ J) : α x = α y := by
  have ht := h.error _ he
  rwa [AddChar.map_sub_eq_div, div_eq_one] at ht

private theorem shift (m : Y) (hm : m ∈ M) (x : Y) (hx : x ∈ L) :
    ∃ y, ∃ hy : y ∈ L, e y = e m * e x * (e m)⁻¹ ∧
      α y = α (b m x) * α x ∧
      (C.η (h.elt y hy))⁻¹ = α (b m x) * (C.η (h.elt x hx))⁻¹ := by
  obtain ⟨y, hy, v, hv, hey, hev, hd, hy', hv'⟩ := h.linearize m hm x hx
  refine ⟨y, hy, hey, (h.eq_of_error hy').trans (α.map_add_eq_mul _ _), ?_⟩
  have hk : h.elt y hy = h.elt v hv * h.elt x hx := by
    apply Subtype.ext
    change MulAut.conj a (e y) = MulAut.conj a (e v) * MulAut.conj a (e x)
    rw [← map_mul, hev, inv_mul_cancel_right]
  rw [hk, map_mul, mul_inv, h.deep v hv hd _ rfl, h.eq_of_error hv']

private theorem product (x y m : Y) (hx : x ∈ L) (hy : y ∈ L)
    (he : e y = e m * e x * (e m)⁻¹) :
    (h.elt y hy).val * (a * e m * a⁻¹) = (a * e m * a⁻¹) * (h.elt x hx).val := by
  change MulAut.conj a (e y) * MulAut.conj a (e m) =
    MulAut.conj a (e m) * MulAut.conj a (e x)
  rw [← map_mul, ← map_mul, he, inv_mul_cancel_right]

private theorem criterion (m : Y) (hm : m ∈ M) :
    C.Intertwines (a * e m * a⁻¹) ↔ m ∈ L ⊔ Z := by
  rw [← h.dual m]
  constructor
  · intro hi x hx
    obtain ⟨y, hy, he, _, hs⟩ := h.shift m hm x hx
    rw [hi _ _ (h.product x y m hx hy he)] at hs
    exact mul_right_cancel (hs.symm.trans (one_mul _).symm)
  · intro hd k l hk
    obtain ⟨x, hx, rfl⟩ := h.coordinates l
    obtain ⟨y, hy, he, _, hs⟩ := h.shift m hm x hx
    have heq : k = h.elt y hy := Subtype.ext (mul_right_cancel
      (hk.trans (h.product x y m hx hy he).symm))
    rw [hd x hx, one_mul] at hs
    rw [heq]
    exact inv_injective hs

private theorem deep_of_trivial (x : Y) (hx : x ∈ L)
    (ht : ∀ m ∈ M, α (b m x) = 1) : ∃ l ∈ L, x - (l + l) ∈ Z := by
  obtain ⟨u, _, hu⟩ := h.half x hx
  have hmem : u ∈ L ⊔ Z := by
    apply (h.dual u).mp
    intro z hz
    obtain ⟨v, hv, hv'⟩ := h.half z hz
    have hbr : b u z = -b v x := by
      rw [h.skew, ← hu, ← hv', map_add, AddMonoidHom.add_apply, map_add]
    rw [hbr, AddChar.map_neg_eq_inv, ht v hv, inv_one]
  obtain ⟨l, hl, z, hz, rfl⟩ := AddSubgroup.mem_sup.mp hmem
  refine ⟨l, hl, ?_⟩
  rw [← hu, add_add_add_comm, add_sub_cancel_left]
  exact Z.add_mem hz hz

private theorem phase (x : Y) (hx : x ∈ L) :
    ∃ χ : Multiplicative (M ⧸ L.addSubgroupOf M) →* ℂˣ,
      ∀ m : M, χ (ofAdd (m : M ⧸ L.addSubgroupOf M)) = α (b m.val x) := by
  let φ : AddChar M ℂˣ := α.compAddMonoidHom ((b.flip x).comp M.subtype)
  have hz : ∀ m ∈ L.addSubgroupOf M, φ m = 1 := by
    intro m hm
    exact (h.dual m.val).mpr (show m.val ∈ L ⊔ Z from le_sup_left (a := L) (b := Z) hm) x hx
  let ψ : AddChar (M ⧸ L.addSubgroupOf M) ℂˣ := AddChar.toAddMonoidHomEquiv.symm
    (QuotientAddGroup.lift _ φ.toAddMonoidHom fun m hm =>
      (AddMonoidHom.mem_ker).mpr (by simp [hz m hm]))
  exact ⟨ψ.toMonoidHom, fun _ => rfl⟩

private theorem reflect (m : M) (g : G)
    (hg : e m.val * g * (e m.val)⁻¹ ∈ e '' (L : Set Y)) : g ∈ e '' (L : Set Y) := by
  obtain ⟨x, hx, he⟩ := hg
  obtain ⟨y, hy, hey, _⟩ := h.shift (-m.val) (M.neg_mem m.property) x hx
  refine ⟨y, hy, ?_⟩
  rw [hey, h.inverse m.val m.property, he, inv_inv, mul_assoc, inv_mul_cancel_right,
    inv_mul_cancel_left]

private theorem common [IsTopologicalGroup G] [IsTopologicalAddGroup Y] :
    CommonPhase.{g,y,y} e L
      (Hecke.TestFunction.pullback (Distribution.conjugationHomeomorph a) C.f)
      (fun x => (μ.real (C.K : Set G) : ℂ)⁻¹ * (α x : ℂ)) := by
  classical
  let Q := M ⧸ L.addSubgroupOf M
  have : CompactSpace M := isCompact_iff_compactSpace.mp h.compact
  have : Finite Q := AddSubgroup.quotient_finite_of_isOpen _
    (AddSubgroup.addSubgroupOf_isOpen _ _ h.isOpen)
  let := Fintype.ofFinite Q
  have hrep : ∀ q : Q, ∃ m : M, (m : Q) = q := QuotientAddGroup.mk_surjective
  choose r hr using hrep
  refine ⟨?_, Multiplicative Q, inferInstance, inferInstance, fun i => e (r i.toAdd).val,
    fun i g => h.reflect (r i.toAdd) g, ?_⟩
  · intro g hg
    exact (h.image g).1 (by_contra fun hn => hg (C.off_group _ hn))
  intro x hx
  obtain ⟨χ, hχ⟩ := h.phase x hx
  refine ⟨χ, ?_, ?_⟩
  · intro ht
    have hd : ∀ m ∈ M, α (b m x) = 1 := by
      intro m hm
      rw [← hχ ⟨m, hm⟩, ht]
      rfl
    have ha := h.deep x hx (h.deep_of_trivial x hx hd) (h.elt x hx) rfl
    change C.f (h.elt x hx) = _
    rw [C.on_group, ← Units.val_inv_eq_inv_val, ha]
  · intro i
    obtain ⟨y, hy, hey, ha, hk⟩ := h.shift _ (r i.toAdd).property x hx
    have hs := hχ (r i.toAdd)
    rw [hr, ofAdd_toAdd] at hs
    refine ⟨y, hy, hey, ?_, ?_⟩
    · change C.f (h.elt y hy) = (χ i : ℂ) * C.f (h.elt x hx)
      rw [C.on_group, C.on_group, ← Units.val_inv_eq_inv_val,
        ← Units.val_inv_eq_inv_val, hk, ← hs, Units.val_mul, mul_left_comm]
    · dsimp only
      rw [ha, ← hs, Units.val_mul, mul_left_comm]

end BracketChart

theorem bracketPhase : BracketPhaseStatement.{g,y} := by
  intro G _ _ _ _ μ C a Y _ _ _ e L M Z J b α h
  refine ⟨h.common, h.criterion, ?_⟩
  intro p hp hz m hm he hi
  obtain ⟨l, hl, z, hZ, hlz⟩ := AddSubgroup.mem_sup.mp ((h.criterion m hm).mp hi)
  have hp' : p l = m := by
    rw [← he, ← hlz, map_add, hz z hZ, add_zero]
  exact (h.image _).mpr ⟨m, hp' ▸ hp l hl, rfl⟩

end Langlands.Endoscopy.Tempered
