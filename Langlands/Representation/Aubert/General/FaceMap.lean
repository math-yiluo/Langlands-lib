import Langlands.Representation.Aubert.General.FaceDifferential
import Langlands.Representation.Aubert.General.TerminalLinear

/-! # Maps into a face of a signed cut complex -/

noncomputable section
open CategoryTheory Finset
universe uI uC vC uD vD

namespace Langlands.Aubert.CutComplex

variable {ι κ : Type uI} [LinearOrder ι] [Fintype ι] [LinearOrder κ] [Fintype κ]
  {C : Type uC} [Category.{vC} C] [Preadditive C] [Linear ℂ C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [Linear ℂ D]
  {k : ℕ}

/-- Index of the corresponding summand of the larger degree. -/
def faceIndex (e : ι ↪ κ) (s : {s : Finset ι // s.card = k}) :
    {t : Finset κ // t.card = Fintype.card κ - Fintype.card ι + k} :=
  ⟨face e s.val, (face_card e s.val).trans (congrArg (_ + ·) s.property)⟩

/-- The outgoing edges of a cut set correspond bijectively to those of its face image. -/
def faceEdges (e : ι ↪ κ) (s : Finset ι) : ↥(univ \ s) ≃ ↥(univ \ face e s) :=
  Equiv.ofBijective (fun i => ⟨e i.val, by rw [face_compl]; exact mem_map_of_mem e i.property⟩)
    ⟨fun _ _ h => Subtype.ext (e.injective (congrArg Subtype.val h)), by
      rintro ⟨j, hj⟩
      rw [face_compl] at hj
      obtain ⟨i, hi, he⟩ := mem_map.mp hj
      exact ⟨⟨i, hi⟩, Subtype.ext he⟩⟩

/-- The data of the degrees and outgoing arrows needed to calculate a face map.
The inclusions and projections exhibit the finite direct sums. -/
structure SignedDegrees (ι : Type uI) [LinearOrder ι] [Fintype ι]
    (C : Type uC) [Category.{vC} C] [Preadditive C] [Linear ℂ C] where
  term : Finset ι → C
  edge : ∀ {s t}, s ⊆ t → (term s ⟶ term t)
  degree : ℕ → C
  inc : ∀ {k} (s : {s : Finset ι // s.card = k}), term s.val ⟶ degree k
  proj : ∀ {k} (s : {s : Finset ι // s.card = k}), degree k ⟶ term s.val
  inc_proj : ∀ {k} (s : {s : Finset ι // s.card = k}), inc s ≫ proj s = 𝟙 _
  inc_proj_ne : ∀ {k} (s t : {s : Finset ι // s.card = k}), s ≠ t → inc s ≫ proj t = 0
  sum_proj_inc : ∀ k, ∑ s : {s : Finset ι // s.card = k}, proj s ≫ inc s = 𝟙 (degree k)
  diff : ∀ k, degree k ⟶ degree (k+1)
  inc_diff : ∀ {k} (s : {s : Finset ι // s.card = k}), inc s ≫ diff k =
    ∑ i : ↥(univ \ s.val), sign (insert i.val s.val) i.val •
      (edge (subset_insert i.val s.val) ≫ inc (nextIndex s i))

namespace SignedDegrees
variable (A : SignedDegrees ι C) (B : SignedDegrees κ C)

/-- An additive linear functor transports the displayed direct sums and signed arrows. -/
def map (F : C ⥤ D) [F.Additive] [F.Linear ℂ] : SignedDegrees ι D where
  term s := F.obj (A.term s)
  edge h := F.map (A.edge h)
  degree k := F.obj (A.degree k)
  inc s := F.map (A.inc s)
  proj s := F.map (A.proj s)
  inc_proj s := by rw [← F.map_comp, A.inc_proj, F.map_id]
  inc_proj_ne s t h := by rw [← F.map_comp, A.inc_proj_ne s t h, F.map_zero]
  sum_proj_inc k := by
    simpa only [Functor.map_sum, Functor.map_comp, F.map_id] using
      congrArg F.map (A.sum_proj_inc k)
  diff k := F.map (A.diff k)
  inc_diff s := by
    rw [← F.map_comp, A.inc_diff, F.map_sum]
    apply sum_congr rfl
    intro i _
    erw [F.map_smul, F.map_comp]
    rfl

theorem hom_ext {Z : C} {f g : A.degree k ⟶ Z}
    (h : ∀ s, A.inc s ≫ f = A.inc s ≫ g) : f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← A.sum_proj_inc,
    Preadditive.sum_comp, Preadditive.sum_comp]
  exact sum_congr rfl (fun s _ => by rw [Category.assoc, h s, Category.assoc])

variable (e : ι ↪ κ) (a : ∀ s, A.term s ⟶ B.term (face e s))

/-- Place each summand at its face image, correcting for the two root orders. -/
def faceMap (k : ℕ) : A.degree k ⟶ B.degree (Fintype.card κ - Fintype.card ι + k) :=
  ∑ s : {s : Finset ι // s.card = k},
    A.proj s ≫ (faceSign e s.val • (a s.val ≫ B.inc (faceIndex e s)))

@[reassoc] theorem inc_faceMap (s : {s : Finset ι // s.card = k}) :
    A.inc s ≫ A.faceMap B e a k = faceSign e s.val • (a s.val ≫ B.inc (faceIndex e s)) := by
  unfold faceMap
  rw [Preadditive.comp_sum, sum_eq_single s, ← Category.assoc, A.inc_proj, Category.id_comp]
  · intro t _ hne
    rw [← Category.assoc, A.inc_proj_ne _ _ hne.symm, Limits.zero_comp]
  · simp

omit [LinearOrder ι] in
private theorem face_edge_inc {s : Finset ι} (t : {t : Finset ι // t.card = k})
    (u : {u : Finset κ // u.card = Fintype.card κ - Fintype.card ι + k})
    (hst : s ⊆ t.val) (hsu : face e s ⊆ u.val) (he : face e t.val = u.val) :
    B.edge (face_mono e hst) ≫ B.inc (faceIndex e t) = B.edge hsu ≫ B.inc u := by
  have hu : u = faceIndex e t := Subtype.ext he.symm
  subst u
  rfl

theorem diff_faceMap (ha : ∀ {s t : Finset ι} (hst : s ⊆ t),
    A.edge hst ≫ a t = a s ≫ B.edge (face_mono e hst)) (k : ℕ) :
    A.diff k ≫ A.faceMap B e a (k+1) =
      A.faceMap B e a k ≫ B.diff (Fintype.card κ - Fintype.card ι + k) := by
  apply A.hom_ext
  intro s
  erw [← Category.assoc, A.inc_diff, Preadditive.sum_comp, ← Category.assoc, inc_faceMap,
    Linear.smul_comp, Category.assoc, B.inc_diff, Preadditive.comp_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (faceEdges e s.val) _ _ fun i => ?_
  erw [Linear.smul_comp, Category.assoc, inc_faceMap, Linear.comp_smul, smul_smul,
    ← Category.assoc, ha, Category.assoc, Linear.comp_smul, smul_smul]
  have hs := faceSign_insert e s.val i.val (mem_sdiff.mp i.property).2
  refine congrArg₂ (fun (c : ℂ) (f : B.term (face e s.val) ⟶ B.degree (Fintype.card κ - Fintype.card ι + k + 1)) =>
    c • (a s.val ≫ f)) hs ?_
  exact B.face_edge_inc e (nextIndex s i)
    (nextIndex (faceIndex e s) (faceEdges e s.val i)) (subset_insert _ _) (subset_insert _ _)
    (face_insert e s.val i.val)

/-- A commuting square on each term induces a commuting square on the degrees. -/
theorem faceMap_naturality (A' : SignedDegrees ι C) (B' : SignedDegrees κ C)
    (a' : ∀ s, A'.term s ⟶ B'.term (face e s)) (k : ℕ)
    (f : A.degree k ⟶ A'.degree k)
    (g : B.degree (Fintype.card κ - Fintype.card ι + k) ⟶ B'.degree (Fintype.card κ - Fintype.card ι + k))
    (x : ∀ s, A.term s ⟶ A'.term s) (y : ∀ t, B.term t ⟶ B'.term t)
    (hf : ∀ s, A.inc s ≫ f = x s.val ≫ A'.inc s)
    (hg : ∀ t, B.inc t ≫ g = y t.val ≫ B'.inc t)
    (ha : ∀ s, x s ≫ a' s = a s ≫ y (face e s)) :
    f ≫ A'.faceMap B' e a' k = A.faceMap B e a k ≫ g := by
  apply A.hom_ext
  intro s
  erw [← Category.assoc, hf, Category.assoc, inc_faceMap, Linear.comp_smul,
    ← Category.assoc, ha, Category.assoc, ← Category.assoc (A.inc s), inc_faceMap,
    Linear.smul_comp, Category.assoc, hg]
  rfl

end SignedDegrees
end Langlands.Aubert.CutComplex
