import Langlands.Endoscopy.Weighted.DiagramLatticeNorm
import Langlands.Endoscopy.Weighted.DiagramAmbientSection

/-! # The connected centralizer on indivisible restricted directions -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagramAmbient
open Nonstandard DiagramRootSymmetry DiagramAmbientRegular
open scoped Classical

variable {D D' E A B H G : BasedDatum.{0,0,0}} {T : DiagramTorusMaps D D' E A B}
  {P : DiagramRootTable T} (C : DiagramAmbient P H G)
  (hb : T.θ.indexEquiv '' D.simple = D.simple)
  {K : Type} [Field K] {ε : D'.X →+ Additive Kˣ} (hc : HasDiagramCentralizerRoots C ε)

/-- The norm value on the indivisible direction, including directions
which do not give centralizer roots. -/
def normValue (hb : T.θ.indexEquiv '' D.simple = D.simple) (ε : D'.X →+ Additive Kˣ)
    (r : Roots C) : Kˣ := (ε (C.orbitAt hb r).χ).toMul

include hc in
theorem centralizer_lift (j : G.I) : ∃ i, (∃ χ, IsDiagramNorm T i χ ∧
    ((ε χ).toMul : K) = diagramRootSign C K i) ∧ diagramRestriction C i = G.datum.root' j := by
  have h : G.datum.root' j ∈ Set.range G.datum.root' := ⟨j,rfl⟩
  rw [hc] at h
  exact h

/-- Projection of a centralizer root onto its indivisible direction. -/
def centralizerIndex (hb : T.θ.indexEquiv '' D.simple = D.simple)
    (hc : HasDiagramCentralizerRoots C ε) (j : G.I) : Roots C :=
  C.primitiveRestriction hb (C.centralizer_lift hc j).choose

include hb hc

theorem centralizerIndex_eq {j : G.I} {r : Roots C} : C.centralizerIndex hb hc j = r ↔
    G.datum.root' j = r.val ∨ ∀ y, G.datum.root' j y = 2 * r.val y := by
  rw [centralizerIndex,C.primitive_eq hb,Over,(C.centralizer_lift hc j).choose_spec.2]

theorem centralizer_single (r : Roots C) :
    (∃ j, G.datum.root' j = r.val) ↔ C.normValue hb ε r = 1 := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨i,⟨χ,hχ,hv⟩,hi⟩ := C.centralizer_lift hc j
    have e := hi.trans hj
    have hn : ¬DiagramHasHalfRoot C i := by
      obtain ⟨a,ha,ea⟩ := r.property
      rintro ⟨b,hb'⟩
      refine ha ⟨b, fun y => ?_⟩
      change diagramRestriction C a y = _
      rw [ea,← e]
      exact hb' y
    apply Units.ext
    rw [normValue,C.norm_eq_of_over hb (r := r) (Or.inl e) hχ,hv]
    simp [diagramRootSign,hn]
  · intro h
    change r.val ∈ Set.range G.datum.root'
    rw [hc]
    refine ⟨(C.orbitAt hb r).α, ⟨_,(C.orbitAt hb r).norm,?_⟩,C.orbitAt_val hb r⟩
    change (C.normValue hb ε r : K) = _
    simp [h,diagramRootSign,(C.orbitAt hb r).indivisible]

theorem centralizer_double (r : Roots C) :
    (∃ j, ∀ y, G.datum.root' j y = 2 * r.val y) ↔ C.multiple r ∧ C.normValue hb ε r = -1 := by
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨i,⟨χ,hχ,hv⟩,hi⟩ := C.centralizer_lift hc j
    have e : ∀ y, diagramRestriction C i y = 2 * r.val y := by rw [hi]; exact hj
    have hh : DiagramHasHalfRoot C i := ⟨(C.orbitAt hb r).α, fun y => by
      change diagramRestriction C i y = 2 * diagramRestriction C (C.orbitAt hb r).α y
      rw [C.orbitAt_val hb,e]⟩
    refine ⟨⟨i,e⟩,Units.ext ?_⟩
    rw [normValue,C.norm_eq_of_over hb (r := r) (Or.inr e) hχ,hv]
    simp [diagramRootSign,hh]
  · rintro ⟨⟨i,e⟩,hv⟩
    obtain ⟨χ,hχ⟩ := (existsUnique_norm T i).exists
    have hh : DiagramHasHalfRoot C i := ⟨(C.orbitAt hb r).α, fun y => by
      change diagramRestriction C i y = 2 * diagramRestriction C (C.orbitAt hb r).α y
      rw [C.orbitAt_val hb,e]⟩
    have h : diagramRestriction C i ∈ Set.range G.datum.root' := by
      rw [hc]
      refine ⟨i,⟨χ,hχ,?_⟩,rfl⟩
      rw [← C.norm_eq_of_over hb (r := r) (Or.inr e) hχ]
      change (C.normValue hb ε r : K) = _
      simp [hv,diagramRootSign,hh]
    obtain ⟨j,hj⟩ := h
    exact ⟨j,fun y => by rw [hj,e]⟩

theorem centralizer_occurs (r : Roots C) : r ∈ Set.range (C.centralizerIndex hb hc) ↔
    C.normValue hb ε r = 1 ∨ C.multiple r ∧ C.normValue hb ε r = -1 := by
  simp only [Set.mem_range,C.centralizerIndex_eq hb hc,exists_or,
    C.centralizer_single hb hc,C.centralizer_double hb hc]

theorem centralizer_index_injective [CharZero K] : Function.Injective (C.centralizerIndex hb hc) := by
  intro i j e
  let r := C.centralizerIndex hb hc j
  have h₁ : C.centralizerIndex hb hc i = r := e
  have h₂ : C.centralizerIndex hb hc j = r := rfl
  have hn (a b : G.I) (ha : G.datum.root' a = r.val) (hb' : ∀ y, G.datum.root' b y = 2 * r.val y) : False := by
    have hp := (C.centralizer_single hb hc r).mp ⟨a,ha⟩
    have hm := ((C.centralizer_double hb hc r).mp ⟨b,hb'⟩).2
    have h : (1 : K) = -1 := by simpa using congrArg Units.val (hp.symm.trans hm)
    norm_num at h
  apply G.datum.root.injective
  apply (LinearMap.IsPerfPair.bijective_left G.datum.toLinearMap).injective
  change G.datum.root' i = G.datum.root' j
  rcases (C.centralizerIndex_eq hb hc).mp h₁ with hi|hi <;>
    rcases (C.centralizerIndex_eq hb hc).mp h₂ with hj|hj
  · exact hi.trans hj.symm
  · exact (hn i j hi hj).elim
  · exact (hn j i hj hi).elim
  · exact LinearMap.ext fun y => (hi y).trans (hj y).symm

variable {Λ L : Type*} [Group Λ] [Group L]
  (a : DiagramRootSymmetry C Λ) (o : RootOrientation L G.I) (pull : Λ →* L)

theorem centralizer_chamber (y : G.Y)
    (h : ∀ j, j ∈ o.pos ↔ 0 < G.datum.root' j y)
    (h' : ∀ r : Roots C, a.positive r.val ↔ 0 < r.val y) (j : G.I) :
    j ∈ o.pos ↔ a.positive (C.centralizerIndex hb hc j).val := by
  rw [h,h']
  rcases (C.centralizerIndex_eq hb hc (j := j)).mp rfl with he|he
  · rw [he]
  · rw [he]
    omega

/-- Restrict the centralizer orientation to the common directions. -/
def centralizerProjection (hb : T.θ.indexEquiv '' D.simple = D.simple)
    (hc : HasDiagramCentralizerRoots C ε)
    (hp : ∀ j, j ∈ o.pos ↔ a.positive (C.centralizerIndex hb hc j).val)
    (ha : ∀ g j y, G.datum.root' (o.act (pull g) j) y = G.datum.root' j (a.act g⁻¹ y)) :
    a.orientation.Projection o pull where
  index := C.centralizerIndex hb hc
  positive := hp
  equiv g j := by
    apply (C.centralizerIndex_eq hb hc).mpr
    rcases (C.centralizerIndex_eq hb hc (j := j)).mp rfl with h|h
    · left
      ext y
      rw [ha,h]
      rfl
    · right
      intro y
      rw [ha,h]
      rfl

end Langlands.Endoscopy.Weighted.DiagramAmbient
