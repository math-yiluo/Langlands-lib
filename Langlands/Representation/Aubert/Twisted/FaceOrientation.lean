import Langlands.Representation.Aubert.General.FaceMap
import Langlands.Representation.Aubert.Twisted.OrientationProof

/-! # Component action on a signed face of the cut complex -/

noncomputable section
open CategoryTheory Finset
universe uI uC vC

namespace Langlands.Aubert.Twisted
open CutComplex

variable {ι κ : Type uI} (e : ι ↪ κ) (a : Equiv.Perm ι) (b : Equiv.Perm κ)

variable (h : ∀ i, b (e i) = e (a i))

include h in
theorem map_embedded_roots (s : Finset ι) :
    (s.map e).map b.toEmbedding = (s.map a.toEmbedding).map e := by
  rw [map_map, map_map]
  exact congrArg (fun f : ι ↪ κ => s.map f) (Function.Embedding.ext h)

variable [Fintype ι] [LinearOrder κ] [Fintype κ]

/-- Simple roots removed before the first Levi degree. -/
def exteriorRoots : Finset κ := univ \ univ.map e

include h in
theorem map_exteriorRoots :
    (exteriorRoots e).map b.toEmbedding = exteriorRoots e := by
  rw [exteriorRoots, Finset.map_sdiff, map_univ_equiv, map_embedded_roots e a b h, map_univ_equiv]

include h in
theorem map_face (s : Finset ι) :
    (face e s).map b.toEmbedding = face e (s.map a.toEmbedding) := by
  change (exteriorRoots e ∪ s.map e).map b.toEmbedding =
    exteriorRoots e ∪ (s.map a.toEmbedding).map e
  rw [map_union, map_exteriorRoots e a b h, map_embedded_roots e a b h]

variable [LinearOrder ι]

include h in
/-- The determinant discrepancy between the ambient and Levi root actions
is the determinant on the exterior roots, independent of the cut. -/
theorem orientationSign_face (s : Finset ι) :
    orientationSign b (face e s) * faceSign e s =
      orientationSign b (exteriorRoots e) * orientationSign a s *
        faceSign e (s.map a.toEmbedding) := by
  induction s using Finset.induction_on with
  | empty => simp [face, exteriorRoots, faceSign, orientationSign, inversionCount]
  | @insert i s hi ih =>
    have hi' : a i ∉ s.map a.toEmbedding := by
      simpa only [← Equiv.toEmbedding_apply a, mem_map'] using hi
    have hj : e i ∉ face e s := by rwa [mem_face]
    have hb := orientationSign_mul_sign b _ _ (mem_insert_self (e i) (face e s))
    rw [erase_insert hj, map_insert, map_face e a b h, Equiv.toEmbedding_apply, h] at hb
    have ha := orientationSign_mul_sign a _ _ (mem_insert_self i s)
    rw [erase_insert hi, map_insert, Equiv.toEmbedding_apply] at ha
    apply mul_left_cancel₀ (show CutComplex.sign (insert i s) i ≠ 0 from
      pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    rw [face_insert, map_insert, Equiv.toEmbedding_apply]
    calc
      _ = orientationSign b (insert (e i) (face e s)) *
          (CutComplex.sign (insert i s) i * faceSign e (insert i s)) := by ac_rfl
      _ = (orientationSign b (insert (e i) (face e s)) *
          CutComplex.sign (insert (e i) (face e s)) (e i)) * faceSign e s := by
        rw [faceSign_insert e s i hi]
        ac_rfl
      _ = CutComplex.sign (insert (e (a i)) (face e (s.map a.toEmbedding))) (e (a i)) *
          (orientationSign b (face e s) * faceSign e s) := by rw [hb, mul_assoc]
      _ = orientationSign b (exteriorRoots e) *
          (CutComplex.sign (insert (a i) (s.map a.toEmbedding)) (a i) * orientationSign a s) *
          faceSign e (insert (a i) (s.map a.toEmbedding)) := by
        rw [ih, mul_assoc _ _ (faceSign e (insert _ _)),
          mul_right_comm (CutComplex.sign _ _) (orientationSign a s),
          faceSign_insert e _ _ hi']
        ac_rfl
      _ = _ := by rw [← ha]; ac_rfl

/-- Reindex the summands of a fixed cut degree. -/
def permuteCut (p : Equiv.Perm ι) {k : ℕ} (s : {s : Finset ι // s.card = k}) :
    {s : Finset ι // s.card = k} :=
  ⟨s.val.map p.toEmbedding, (card_map _).trans s.property⟩

include h in
omit [LinearOrder ι] in
theorem permuteCut_faceIndex {k : ℕ} (s : {s : Finset ι // s.card = k}) :
    permuteCut b (faceIndex e s) = faceIndex e (permuteCut a s) :=
  Subtype.ext (map_face e a b h s.val)

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [Linear ℂ C]

include h in
/-- Component actions with commuting unsigned term maps intertwine the two
signed face maps up to the exterior determinant. -/
theorem faceMap_component (A A' : SignedDegrees ι C) (B B' : SignedDegrees κ C)
    (u : ∀ s, A.term s ⟶ B.term (face e s)) (u' : ∀ s, A'.term s ⟶ B'.term (face e s))
    (k : ℕ) (f : A.degree k ⟶ A'.degree k)
    (g : B.degree (Fintype.card κ - Fintype.card ι + k) ⟶
      B'.degree (Fintype.card κ - Fintype.card ι + k))
    (x : ∀ s, A.term s ⟶ A'.term (s.map a.toEmbedding))
    (y : ∀ s, B.term (face e s) ⟶ B'.term (face e (s.map a.toEmbedding)))
    (hf : ∀ s, A.inc s ≫ f = orientationSign a s.val • (x s.val ≫ A'.inc (permuteCut a s)))
    (hg : ∀ s : {s : Finset ι // s.card = k}, B.inc (faceIndex e s) ≫ g =
      orientationSign b (face e s.val) • (y s.val ≫ B'.inc (faceIndex e (permuteCut a s))))
    (hu : ∀ s, u s ≫ y s = x s ≫ u' (s.map a.toEmbedding)) :
    A.faceMap B e u k ≫ g =
      orientationSign b (exteriorRoots e) • (f ≫ A'.faceMap B' e u' k) := by
  apply A.hom_ext
  intro s
  erw [← Category.assoc, SignedDegrees.inc_faceMap, Linear.smul_comp, Category.assoc,
    hg, Linear.comp_smul, smul_smul, mul_comm, orientationSign_face e a b h,
    ← Category.assoc, hu, Category.assoc, Linear.comp_smul, ← Category.assoc (A.inc s) f, hf,
    Linear.smul_comp, Category.assoc, SignedDegrees.inc_faceMap, Linear.comp_smul,
    smul_smul, smul_smul, mul_assoc]
  rfl

end Langlands.Aubert.Twisted
