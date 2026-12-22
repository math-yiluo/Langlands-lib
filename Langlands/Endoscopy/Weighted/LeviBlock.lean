import Langlands.Endoscopy.Weighted.HeightBlockRestriction

/-! # Products of measured height blocks with descent on a Levi interval -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open GMFamily Classical MeasureTheory
universe u v w x y i

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R Q : Finset E} {a : Submodule ℝ E}

namespace HeightBlock

variable (B : HeightBlock.{u,v,w} a) (C : HeightBlock.{u,x,y} a)

/-- The two parts have independent classes and product measures. Add their
heights before projecting the vertices and taking volume. -/
def product : HeightBlock.{u,max v x,max w y} a where
  C := B.C × C.C
  X c := B.X c.1 × C.X c.2
  ν c := (B.ν c.1).prod (C.ν c.2)
  f c t := B.f c.1 t.1 * C.f c.2 t.2
  H c t := B.H c.1 t.1 + C.H c.2 t.2

theorem product_value (R : Finset E) : (B.product C).value R = B.total R C := rfl

theorem product_faceValue (hR : IsRootSet R) (ha : IsLeviSpace R a) (hQ : Q ∈ faces R a) :
    (B.product C).faceValue R (faceSpace R a Q) Q =
      (B.restrictFace Q).total (leviRoots R Q) (C.restrictFace Q) := by
  rw [faceValue_eq_value _ hR ha hQ]
  rfl

variable {B C}

theorem Admissible.product (hB : B.Admissible R) (hC : C.Admissible R)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) : (B.product C).Admissible R where
  sfinite c := by
    have := hB.sfinite c.1
    have := hC.sfinite c.2
    change SFinite ((B.ν c.1).prod (C.ν c.2))
    infer_instance
  positive c t hf := by
    obtain ⟨hb, hc⟩ := mul_ne_zero_iff.mp
      (show B.f c.1 t.1 * C.f c.2 t.2 ≠ 0 from hf)
    change IsPositiveOrthogonalSet R a (-(B.H c.1 t.1 + C.H c.2 t.2))
    rw [neg_add]
    exact SplittingFaces.positive_add (hB.positive _ _ hb) (hC.positive _ _ hc)
  integrable Q hQ c := by
    rw [funext ((B.product C).faceTerm_eq_hull hR ha hQ c)]
    exact total_integrable (isRootSet_leviRoots hR hQ)
      (isLeviSpace_leviRoots_of_mem_faces hR ha hQ)
      (hB.restrictFace hR ha hQ) (hC.restrictFace hR ha hQ) c

end HeightBlock

variable {ι : Type i} [Fintype ι] [PartialOrder ι] [OrderBot ι] {D : LeviSpaces ι E}

/-- Splitting at one Levi, with independent descents for the two blocks. -/
theorem LeviRootRow.total_eq_sum {L : ι} (T : LeviRootRow D L)
    {B : HeightBlock.{u,v,w} (D.flat ⊥)} {C : HeightBlock.{u,x,y} (D.flat ⊥)}
    {J K : ι → ℂ} (hB : B.Admissible T.R) (hC : C.Admissible T.R)
    (hj : T.Descends B J) (hk : T.Descends C K) :
    B.total T.R C = ∑ A, ∑ A', (D.d L A A' : ℂ) * J A * K A' := by
  obtain ⟨S⟩ := SplittingFaces.nonempty T.root T.levi
  rw [HeightBlock.total_split S T.root T.levi hB hC]
  simp only [mul_assoc]
  refine T.sum _ _ ?_
  intro A A' hd
  obtain ⟨ha, ha', -⟩ := (D.d_ne_zero_iff L A A').mp hd
  obtain ⟨hQ, hA, hQ', hA'⟩ := S.faces T.root T.levi
    (T.mem.mpr ha) (T.mem.mpr ha') (by rwa [T.coeff ha ha'])
  rw [hj A ha _ hQ hA, hk A' ha' _ hQ' hA']

variable [OrderTop ι]

/-- A block on the full arrangement with the common value of its face
integrals at each Levi. -/
structure LeviBlock (T : LeviRootRow D ⊤) where
  block : HeightBlock.{u,v,w} (D.flat ⊥)
  value : ι → ℂ
  admissible : block.Admissible T.R
  descends : T.Descends block value

namespace LeviBlock

variable {T : LeviRootRow D ⊤} (B : LeviBlock.{u,v,w} T) (C : LeviBlock.{u,x,y} T)

theorem value_top : B.value ⊤ = B.block.value T.R := by
  have hQ : ∅ ∈ faces T.R (D.flat ⊥) :=
    mem_faces_iff.mpr ⟨0, Submodule.zero_mem _, by ext r; simp [posSet]⟩
  have he : faceSpace T.R (D.flat ⊥) ∅ = D.flat ⊤ := by
    rw [faceSpace_eq_centralSpace T.root T.levi hQ, leviRoots_empty, T.center]
  rw [← B.descends ⊤ le_top _ hQ he, ← he, B.block.faceValue_eq_value T.root T.levi hQ,
    leviRoots_empty]
  have hb : B.block.restrictFace ∅ = B.block := by
    simp [HeightBlock.restrictFace]
  rw [hb]

/-- For each face the relative Levi roots realize the entire lower interval. -/
def HasRows (T : LeviRootRow D ⊤) : Prop :=
  ∀ L Q, Q ∈ faces T.R (D.flat ⊥) → faceSpace T.R (D.flat ⊥) Q = D.flat L →
    ∃ U : LeviRootRow D L, U.R = leviRoots T.R Q

theorem product_face (ht : HasRows T) (L : ι) (hQ : Q ∈ faces T.R (D.flat ⊥))
    (he : faceSpace T.R (D.flat ⊥) Q = D.flat L) :
    (B.block.product C.block).faceValue T.R (D.flat L) Q =
      ∑ A, ∑ A', (D.d L A A' : ℂ) * B.value A * C.value A' := by
  obtain ⟨U, hu⟩ := ht L Q hQ he
  rw [← he, HeightBlock.product_faceValue _ _ T.root T.levi hQ, ← hu]
  refine U.total_eq_sum ?_ ?_ (B.descends.restrictFace le_top hQ hu)
    (C.descends.restrictFace le_top hQ hu)
  · rw [hu]
    exact B.admissible.restrictFace T.root T.levi hQ
  · rw [hu]
    exact C.admissible.restrictFace T.root T.levi hQ

omit [FiniteDimensional ℝ E] in
theorem exists_face (T : LeviRootRow D ⊤) (L : ι) :
    ∃ Q ∈ faces T.R (D.flat ⊥), faceSpace T.R (D.flat ⊥) Q = D.flat L :=
  Finset.mem_image.mp (T.mem.mpr (show L ≤ ⊤ from le_top))

/-- Use the actual product integrals at a face for each Levi. -/
def product (ht : HasRows T) : LeviBlock.{u,max v x,max w y} T where
  block := B.block.product C.block
  value L := (B.block.product C.block).faceValue T.R (D.flat L) (exists_face T L).choose
  admissible := B.admissible.product C.admissible T.root T.levi
  descends L _ _ hQ he := (B.product_face C ht L hQ he).trans
    (B.product_face C ht L (exists_face T L).choose_spec.1 (exists_face T L).choose_spec.2).symm

theorem product_value (ht : HasRows T) (L : ι) :
    (B.product C ht).value L =
      ∑ A, ∑ A', (D.d L A A' : ℂ) * B.value A * C.value A' :=
  B.product_face C ht L (exists_face T L).choose_spec.1 (exists_face T L).choose_spec.2

end LeviBlock
end Langlands.Endoscopy.Weighted
