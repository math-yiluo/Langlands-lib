import Langlands.Endoscopy.Weighted.BottomMass

/-! # Unit contributions and finite products of auxiliary blocks -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open MeasureTheory GMFamily Classical Filter

universe u v w
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [PartialOrder ι] [OrderBot ι] [OrderTop ι]
  {D : LeviSpaces ι E} {T : LeviRootRow D ⊤}

/-- Constant vertices in a nonzero Euclidean space give zero volume. -/
theorem projectedWeight_const {I : Type*} [Finite I] [Nonempty I] {W : Submodule ℝ E}
    (hw : W ≠ ⊥) (y : E) : projectedWeight W (fun _ : I => y) = 0 := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hw
  simp [projectedWeight, arthurWeight, Measure.real]

namespace HeightBlock
variable {a : Submodule ℝ E} (B : HeightBlock.{u,v,w} a)

/-- On the support of the density all chambers have the same height,
up to null sets in each class. -/
def ConstantHeights (R : Finset E) : Prop :=
  ∀ c, ∀ᵐ t ∂B.ν c, B.f c t ≠ 0 → ∃ y, ∀ P ∈ parabolics R a, B.H c t P = y

theorem faceValue_zero {R Q : Finset E} (hr : IsRootSet R) (hq : Q ∈ faces R a)
    {L : Submodule ℝ E} (hL : a ⊓ Lᗮ ≠ ⊥) (h : B.ConstantHeights R) :
    B.faceValue R L Q = 0 := by
  obtain ⟨p, hp, rfl⟩ := mem_faces_iff.mp hq
  obtain ⟨S, hs, hps⟩ := exists_parabolic_posSet_subset hr hp
  let I := {S : parabolics R a // posSet R p ⊆ S.val}
  have : Nonempty I := ⟨⟨⟨S, hs⟩, hps⟩⟩
  refine Finset.sum_eq_zero fun c _ => ?_
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h c] with t ht
  change (leviFaceWeight R a L (-(B.H c t)) (posSet R p) : ℂ) * B.f c t = 0
  by_cases hf : B.f c t = 0
  · rw [hf, mul_zero]
  obtain ⟨y, hy⟩ := ht hf
  have he : (fun P : I => (↑((-(B.H c t)) P.val.val) : E)) = fun _ : I => (↑(-y) : E) := by
    funext P
    rw [Pi.neg_apply, hy _ P.val.property]
  rw [leviFaceWeight, he, projectedWeight_const hL, Complex.ofReal_zero, zero_mul]

/-- A one-point block with scalar density and zero heights. -/
def point (a : Submodule ℝ E) (z : ℂ) : HeightBlock.{u,v,w} a where
  C := PUnit.{v+1}
  X _ := PUnit.{w+1}
  ν _ := Measure.dirac PUnit.unit
  f _ _ := z
  H _ _ := 0

omit [FiniteDimensional ℝ E] in
theorem point_mass (z : ℂ) : (point.{u,v,w} a z).mass = z := by
  change (∑ _ : PUnit.{v+1}, ∫ _ : PUnit.{w+1}, z ∂Measure.dirac PUnit.unit) = z
  rw [Fintype.sum_unique, integral_const]
  simp

end HeightBlock

namespace LeviBlock
variable (B : LeviBlock.{u,v,w} T)

theorem value_of_constant (h : B.block.ConstantHeights T.R) (L : ι) :
    B.value L = if L = ⊥ then B.block.mass else 0 := by
  split_ifs with hl
  · rw [hl, value_bot]
  obtain ⟨Q, hQ, he⟩ := exists_face T L
  rw [← B.descends L le_top Q hQ he]
  exact B.block.faceValue_zero T.root hQ (mt D.eq_bot_of_relative_eq_bot hl) h

/-- The factor supported at the bottom Levi, with arbitrary base value. -/
def point (T : LeviRootRow D ⊤) (z : ℂ) : LeviBlock.{u,v,w} T where
  block := HeightBlock.point _ z
  value L := if L = ⊥ then z else 0
  admissible := by
    constructor
    · intro c
      change SFinite (Measure.dirac (PUnit.unit : PUnit.{w+1}))
      infer_instance
    · intro c t hf S hS U hU r hr
      exact ⟨0, le_rfl, by simp [HeightBlock.point]⟩
    · intro Q hQ c
      exact integrable_const (μ := Measure.dirac (PUnit.unit : PUnit.{w+1}))
        ((leviFaceWeight T.R (D.flat ⊥) (faceSpace T.R (D.flat ⊥) Q)
          (-(0 : Finset E → D.flat ⊥)) Q : ℂ) * z)
  descends := by
    intro L hL Q hQ he
    dsimp only
    split_ifs with hl
    · subst L
      simp only [HeightBlock.faceValue, HeightBlock.faceTerm, leviFaceWeight_self T.root hQ,
        Complex.ofReal_one, one_mul]
      exact HeightBlock.point_mass.{u,v,w} (a := D.flat ⊥) z
    · exact HeightBlock.faceValue_zero (HeightBlock.point.{u,v,w} (D.flat ⊥) z)
        T.root hQ (mt D.eq_bot_of_relative_eq_bot hl)
        (fun _ => Eventually.of_forall fun _ _ => ⟨0, fun _ _ => rfl⟩)

@[simp] theorem point_value (z : ℂ) (L : ι) :
    (point.{u,v,w} T z).value L = if L = ⊥ then z else 0 := rfl

/-- Multiply the measured blocks of an ordered finite set of places. The
empty product is the one-point block of mass one. -/
def auxiliaryProduct (ht : HasRows T) : List (LeviBlock.{u,v,w} T) → LeviBlock.{u,v,w} T
  | [] => point T 1
  | B :: Bs => B.product (auxiliaryProduct ht Bs) ht

theorem auxiliaryProduct_bot (ht : HasRows T) (Bs : List (LeviBlock.{u,v,w} T)) :
    (auxiliaryProduct ht Bs).value ⊥ = (Bs.map (fun C => C.value ⊥)).prod := by
  induction Bs with
  | nil => simp [auxiliaryProduct]
  | cons B Bs ih => rw [auxiliaryProduct, product_bot, ih, List.map_cons, List.prod_cons]

theorem auxiliaryProduct_ne_zero (ht : HasRows T) {Bs : List (LeviBlock.{u,v,w} T)}
    (h : ∀ C ∈ Bs, C.value ⊥ ≠ 0) : (auxiliaryProduct ht Bs).value ⊥ ≠ 0 := by
  induction Bs with
  | nil => simp [auxiliaryProduct]
  | cons B Bs ih =>
    rw [auxiliaryProduct, product_bot]
    exact mul_ne_zero (h _ List.mem_cons_self) (ih fun C hc => h C (List.mem_cons_of_mem _ hc))

end LeviBlock
end Langlands.Endoscopy.Weighted
