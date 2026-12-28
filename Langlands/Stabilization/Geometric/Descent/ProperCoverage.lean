import Langlands.Stabilization.Geometric.Descent.ProperGrouping
import Langlands.Stabilization.Geometric.Descent.ProperOrbit

/-! # Coverage of the class sum by the auxiliary global orbits -/

noncomputable section

open Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Stabilization.Geometric.Descent.ProperRow

variable {F : Type} [Field F] [NumberField F] {M : CoefficientSystem.{0,0,0,0} F}
    {W : M.Resolved} {A : CoefficientCase.{0,0,0,0} F} {a : A.D.Γ} {ha : A ∈ W.cases}

/-- Nonzero transfer forces the original proper pair into the right
 semisimple part. No choice of target index remains. -/
theorem exists_row (p : A.C.proper.Pair) (he : p ∈ A.C.lowerEll)
    (hd : (A.C.proper.aux p.1).basis.admissibleΔE p.2.val) (ht : factor (A := A) a p ≠ 0) :
    ∃! x : ↥(properRows A a), x.val.val.1 = p := by
  unfold factor at ht
  cases hm : (A.C.proper.aux p.1).image p.2 with
  | none => simp [hm] at ht
  | some z =>
    rw [hm] at ht
    have hz := Finsupp.mem_support_iff.mpr (show A.D.transfer z a ≠ 0 from ht)
    rw [DistributionBasis.transfer, Finsupp.support_embDomain] at hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz
    refine ⟨⟨⟨(p, z.2), hm⟩, he, hd, ht⟩, rfl, ?_⟩
    exact fun y hy => ProperRow.ext hy

variable {X : ∀ x : ↥(properRows A a), Model ha x} (L : Matches X)

def Relevant (z : Target X) : Prop :=
  z.2.val ∈ ((X (anchor X z.1).1).row (anchor X z.1).2).slice.C.Δell ∧
    factor (A := A) a (originalPair z) ≠ 0

/-- Conditions on attaching a semisimple class, prior to asking about
 any choices of unipotent coordinate within its local orbit. -/
structure Attachment (X : ∀ x : ↥(properRows A a), Model ha x) : Prop where
  elliptic : ∀ z : Target X, Relevant z → originalPair z ∈ A.C.lowerEll
  admissible : ∀ z : Target X, Relevant z →
    (A.C.proper.aux (originalPair z).1).basis.admissibleΔE (originalPair z).2.val
  lift : ∀ z : Target X, Relevant z → ∀ x : ↥(properRows A a), x.val.val.1 = originalPair z →
    ∃ d : (X x).Lifts, (X x).globalClass d = z.1.val

private theorem lift_ext {t w : Lift X} (hc : classOf X t = classOf X w)
    (hp : t.1.val.val.1 = w.1.val.val.1) : t = w := by
  obtain ⟨x, d⟩ := t
  obtain ⟨y, e⟩ := w
  have he : x = y := ProperRow.ext hp
  subst y
  have hk := congrArg Subtype.val hc
  have hd : d = e := (X x).globalClass_injective hk
  subst e
  rfl

theorem Attachment.unique (H : Attachment X) (z : Target X) (hz : Relevant z) :
    ∃! t : Lift X, classOf X t = z.1 ∧ t.1.val.val.1 = originalPair z := by
  obtain ⟨x, hx, _⟩ := exists_row (originalPair z) (H.elliptic z hz) (H.admissible z hz) hz.2
  obtain ⟨d, hd⟩ := H.lift z hz x hx
  have hc : classOf X ⟨x, d⟩ = z.1 := Subtype.ext hd
  exact ⟨⟨x, d⟩, ⟨hc, hx⟩, fun t ht => lift_ext (ht.1.trans hc.symm) (ht.2.trans hx.symm)⟩

private theorem mem_image_sigma {I J : Type*} {U : I → Type*} {V : J → Type*}
    (f : I → J) (g : ∀ i, U i ↪ V (f i)) (i : I) (v : V (f i))
    (h : ∀ j u, (⟨f j, g j u⟩ : Σ k, V k) = ⟨f i, v⟩ → j = i) :
    (⟨f i, v⟩ : Σ k, V k) ∈ Set.range (fun z : Σ j, U j => (⟨f z.1, g z.1 z.2⟩ : Σ k, V k)) ↔
      v ∈ Set.range (g i) := by
  constructor
  · rintro ⟨⟨j, u⟩, hu⟩
    obtain rfl := h j u hu
    exact ⟨u, eq_of_heq (Sigma.mk.inj hu).2⟩
  · rintro ⟨u, rfl⟩
    exact ⟨⟨i, u⟩, rfl⟩

theorem mem_regroup_iff (t : Lift X) (v : Labels X (classOf X t))
    (hp : originalPair (X := X) ⟨classOf X t, v⟩ = t.1.val.val.1) :
    (⟨classOf X t, v⟩ : Target X) ∈ Set.range (regroup L) ↔ v ∈ Set.range (L t).image := by
  refine mem_image_sigma (U := fun s : Lift X => ↥((X s.1).row s.2).indices) (V := Labels X)
    (classOf X) (fun s => (L s).image) t v ?_
  intro s u he
  have hk := congrArg Sigma.fst he
  have hj := congrArg (originalPair (X := X)) he
  exact lift_ext hk (((L s).original u).symm.trans (hj.trans hp))

/-- The precise remaining orbit condition at each relevant coordinate. -/
def OrbitCondition : Prop := ∀ (t : Lift X) (v : Labels X (classOf X t)),
  Relevant (X := X) ⟨classOf X t, v⟩ →
  let r := anchor X (classOf X t)
  v ∈ (X r.1).localSet r.2 (L t).baseImage → v ∈ (X r.1).globalSet r.2 (L t).baseImage

variable (H : Attachment X)

include H in
private theorem covers_of_image (h : ∀ (t : Lift X) (v : Labels X (classOf X t)),
    Relevant (X := X) ⟨classOf X t, v⟩ → originalPair (X := X) ⟨classOf X t, v⟩ = t.1.val.val.1 →
    v ∈ Set.range (L t).image) : Covers L := by
  rintro ⟨c, v⟩ he ht
  obtain ⟨t, ⟨hc, hp⟩, _⟩ := H.unique ⟨c, v⟩ ⟨he, ht⟩
  change classOf X t = c at hc
  subst c
  exact (mem_regroup_iff L t v hp.symm).mpr (h t v ⟨he, ht⟩ hp.symm)

include H in
theorem covers_iff (O : ∀ t, (L t).Actions) : Covers L ↔ OrbitCondition L := by
  constructor
  · intro hc t v hv
    dsimp only
    intro hm
    rw [← (L t).range_image (O t)]
    exact (mem_regroup_iff L t v (((L t).fibre v).mpr hm)).mp (hc _ hv.1 hv.2)
  · intro ho
    apply covers_of_image L H
    intro t v hv hp
    rw [(L t).range_image (O t)]
    exact ho t v hv (((L t).fibre v).mp hp)

include H in
/-- No comparison of the component actions is required at connected
 centralizers. -/
theorem covers_of_connected (hc : ∀ c : Classes X, let t := anchor X c
    ConnectedSpace (fullCentralizer
      ((aux t.1).base.component ((aux t.1).extension.index (X t.1).B.i)).reductive
      ((X t.1).Y.rep t.2.val).image).group.X.left) : Covers L := by
  apply covers_of_image L H
  intro t v _ hp
  let r := anchor X (classOf X t)
  let u : ↥((X t.1).row t.2).indices := ⟨_, (X t.1).base_mem t.2⟩
  exact ⟨u, (X r.1).pair_injective r.2 (hc _) (((L t).original u).trans hp.symm)⟩

end Langlands.Stabilization.Geometric.Descent.ProperRow
