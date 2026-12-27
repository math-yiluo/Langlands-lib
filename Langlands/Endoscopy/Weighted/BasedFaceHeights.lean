import Langlands.Endoscopy.Weighted.TruncatedClassCount
import Langlands.Endoscopy.Weighted.LieClassChangeProof
import Langlands.Endoscopy.Weighted.RestrictedHeights

/-! # Basing measurable height differences at one chamber -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open GMFamily MeasureTheory
open scoped Classical

universe u v w x y
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E} {R : Finset E}

namespace HeightBlock

/-- Each class density and each difference of two chamber heights is measurable.
There is no requirement on the absolute height of a chosen representative. -/
def MeasurableDifferences [MeasurableSpace E] (B : HeightBlock.{u,v,w} a) (R : Finset E) : Prop :=
  (∀ c, Measurable (B.f c)) ∧ ∀ c (P Q : parabolics R a),
    Measurable fun t => B.H c t P.val - B.H c t Q.val

/-- Subtract the height at `P` in each chamber and extend by zero. -/
def based (B : HeightBlock.{u,v,w} a) (P : parabolics R a) : HeightBlock.{u,v,w} a where
  C := B.C
  X := B.X
  ν := B.ν
  f := B.f
  H c t Q := if Q ∈ parabolics R a then B.H c t Q - B.H c t P.val else 0

variable {B : HeightBlock.{u,v,w} a}

theorem MeasurableDifferences.based (P : parabolics R a) [MeasurableSpace E]
    (h : B.MeasurableDifferences R) : (B.based P).MeasurableData := by
  refine ⟨h.1, fun c Q => ?_⟩
  by_cases hq : Q ∈ parabolics R a
  · simp only [HeightBlock.based, hq, ite_true]
    exact h.2 c ⟨Q, hq⟩ P
  · simp only [HeightBlock.based, hq, ite_false]
    exact measurable_const

theorem MeasurableDifferences.product [MeasurableSpace E] [BorelSpace E]
    {C : HeightBlock.{u,x,y} a} (hB : B.MeasurableDifferences R)
    (hC : C.MeasurableDifferences R) : (B.product C).MeasurableDifferences R := by
  refine ⟨fun c => ((hB.1 c.1).comp measurable_fst).mul ((hC.1 c.2).comp measurable_snd), ?_⟩
  intro c P Q
  simp only [HeightBlock.product, Pi.add_apply, add_sub_add_comm]
  exact ((hB.2 c.1 P Q).comp measurable_fst).add ((hC.2 c.2 P Q).comp measurable_snd)

theorem MeasurableDifferences.restrict [MeasurableSpace E] [BorelSpace E]
    {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E']
    [MeasurableSpace E'] [BorelSpace E'] {b : Submodule ℝ E'} {S : Finset E'}
    (C : ChamberRestriction R a S b) (d : ℝ) {A : HeightBlock.{_,v,w} b}
    (hA : A.MeasurableDifferences S) : (C.block d A).MeasurableDifferences R := by
  refine ⟨hA.1, fun c P Q => ?_⟩
  have hm := hA.2 c ⟨_, C.mem _ P.property⟩ ⟨_, C.mem _ Q.property⟩
  simp only [ChamberRestriction.block, ChamberRestriction.heights, ← smul_sub, ← map_sub]
  exact (measurable_const (a := d)).smul
    (C.project.continuous_of_finiteDimensional.measurable.comp hm)

variable (B) (P : parabolics R a)

theorem based_faceTerm (L : Submodule ℝ E) (Q : Finset E) (c : B.C) :
    (B.based P).faceTerm R L Q c = B.faceTerm R L Q c := by
  funext t
  let _ : MeasurableSpace E := borel E
  let _ : BorelSpace E := ⟨rfl⟩
  let V := a ⊓ Lᗮ
  let Y := fun S : {S : parabolics R a // Q ⊆ S.val} =>
    V.orthogonalProjectionOnto ((-(B.H c t)) S.val.val).val
  let b := V.orthogonalProjectionOnto (B.H c t P.val).val
  unfold faceTerm
  refine congrArg (fun v : ℝ => (v : ℂ) * B.f c t) ?_
  change arthurWeight volume (fun S : {S : parabolics R a // Q ⊆ S.val} =>
    V.orthogonalProjectionOnto ((-((B.based P).H c t)) S.val.val).val) = arthurWeight volume Y
  rw [← arthurWeight_add_const volume b Y]
  congr 1
  funext S
  simp only [based, S.val.property, ite_true, Pi.neg_apply, neg_sub, b, Y]
  rw [sub_eq_add_neg, Submodule.coe_add, map_add]

theorem based_faceValue (L : Submodule ℝ E) (Q : Finset E) :
    (B.based P).faceValue R L Q = B.faceValue R L Q := by
  unfold faceValue
  exact Finset.sum_congr rfl fun c _ =>
    congrArg (fun f : B.X c → ℂ => ∫ t, f t ∂B.ν c) (B.based_faceTerm P L Q c)

theorem Admissible.based {B : HeightBlock.{u,v,w} a} (h : B.Admissible R) :
    (B.based P).Admissible R where
  sfinite := h.sfinite
  positive c t ht S hs T ht' v hv := by
    obtain ⟨r, hr, he⟩ := h.positive c t ht S hs T ht' v hv
    refine ⟨r, hr, ?_⟩
    rw [← he]
    simp only [HeightBlock.based, Pi.neg_apply, hs, ht', ite_true]
    abel
  integrable Q hQ c := (B.based_faceTerm P _ Q c).symm ▸ h.integrable Q hQ c

end HeightBlock

namespace LeviBlock
variable {ι : Type*} [Fintype ι] [PartialOrder ι] [OrderBot ι] [OrderTop ι] {G : LeviSpaces ι E}
  {T : LeviRootRow G ⊤} (B : LeviBlock.{u,v,w} T) (P : parabolics T.R (G.flat ⊥))

/-- Use based heights while retaining every prescribed value of the Levi block. -/
def based : LeviBlock.{u,v,w} T where
  block := B.block.based P
  value := B.value
  admissible := B.admissible.based P
  descends A hA Q hQ he := (B.block.based_faceValue P _ Q).trans (B.descends A hA Q hQ he)

end LeviBlock
end Langlands.Endoscopy.Weighted
