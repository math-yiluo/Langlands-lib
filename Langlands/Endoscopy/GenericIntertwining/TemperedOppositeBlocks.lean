import Langlands.Endoscopy.GenericIntertwining.TemperedStandardBlocks
import Langlands.Endoscopy.GenericIntertwining.ClassicalPacketOccurrence
import Langlands.Endoscopy.Parameter.BlockSum

/-! # Duality and temperedness on standard weights -/

noncomputable section
open scoped Classical
namespace Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
open ClassicalTits ClassicalWeight Parameter Parameter.LocalKind ClassicalReflection
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open _root_.Langlands.LocalFactor.NonabelianSystem.DeligneHenniart
open _root_.Langlands.Endoscopy.LocalFactor

universe u v w

variable {W : Type u} [Group W] [TopologicalSpace W] {n m : ℕ} {k : Kind}

/-- Temperedness at a weight, with duality `D` relating the opposite entry away from zero. -/
def TemperedOppositeAt (X : Weight n → Σ d : ℕ, LRep nonarchimedean W d)
    (D : ∀ d, LRep nonarchimedean W d → LRep nonarchimedean W d) (χ : Weight n) : Prop :=
  TemperedL (X χ).2 ∧ (χ ≠ 0 → ∃ Z : LRep nonarchimedean W (X χ).1,
    X (-χ) = ⟨_, Z⟩ ∧ lClassOf Z = lClassOf (D _ (X χ).2))

/-- Temperedness and opposite weight identities throughout the standard representation. -/
def TemperedOppositeBlocks (L : Levi k n) (X : Weight n → Σ d : ℕ, LRep nonarchimedean W d)
    (D : ∀ d, LRep nonarchimedean W d → LRep nonarchimedean W d) : Prop :=
  ∀ χ ∈ standardWeights L, TemperedOppositeAt X D χ

namespace TemperedOppositeBlocks

section Linear
open _root_.Matrix

variable {A B : LRep nonarchimedean W m}

theorem of_class (h : TemperedL A) (he : lClassOf B = lClassOf A) : TemperedL B := by
  obtain ⟨g,hg⟩ : ∃ g : ComplexGL m, ∀ x, g * A.val x = B.val x * g := Quotient.exact he.symm
  apply (IsCompact.image (show IsCompact (closure (Set.range (lWeil A.val))) from h)
    (show Continuous (fun x : ComplexGL m => g * x * g⁻¹) from by fun_prop)).closure_of_subset
  rintro _ ⟨w,rfl⟩
  refine ⟨_, subset_closure (Set.mem_range_self w), ?_⟩
  change g * A.val (w,1) * g⁻¹ = B.val (w,1)
  rw [hg, mul_inv_cancel_right]

theorem of_zero (a : Σ d : ℕ, LRep nonarchimedean W d) (h : a.1 = 0) : TemperedL a.2 := by
  obtain ⟨d,A⟩ := a
  change d = 0 at h
  subst d
  exact (Set.toFinite _).isCompact

theorem of_left {r : ℕ} {Y : LRep nonarchimedean W n} {Z : LRep nonarchimedean W r}
    (h : TemperedL A) (he : IsBlockSum A Y Z) : TemperedL Y := by
  obtain ⟨e,g,hg⟩ := he
  let Q := fun M : Matrix (Fin m) (Fin m) ℂ =>
    (g.val * M * (g⁻¹).val).submatrix (fun i => e (.inl i)) (fun j => e (.inl j))
  have hc : Continuous Q := by
    unfold Q
    fun_prop
  apply CoTempered.MixedBlockShape.boundedOnWeil_of_continuous
    (Y.val.comp (MonoidHom.inl W SL₂)) (A.val.comp (MonoidHom.inl W SL₂)) Q hc h
  intro w
  change (g * A.val (w,1) * g⁻¹).val.submatrix _ _ = (Y.val (w,1)).val
  rw [hg]
  ext i j
  simp [reindex_apply]

theorem of_occurrence {V : Type w} [Group V] [TopologicalSpace V]
    {H : Classification.Index (Classification.Quadratic V)} {ψ : H.Param}
    {Y : LRep nonarchimedean H.Weil H.degree} {Z : LRep nonarchimedean W H.degree}
    (h : RepresentsTemperedParameter H ψ Y)
    (he : ∀ w : W, ∃ v, Y.val (v,1) = Z.val (w,1)) : TemperedL Z := by
  obtain ⟨φ,_,_,hφ⟩ := h
  apply (show IsCompact (closure (Set.range (aWeil φ.val))) from φ.property.2).closure_of_subset
  rintro _ ⟨w,rfl⟩
  obtain ⟨v,hv⟩ := he w
  rw [← hφ] at hv
  exact subset_closure ⟨v,hv⟩

end Linear

variable {X : Weight n → Σ d : ℕ, LRep nonarchimedean W d}
    {D : ∀ d, LRep nonarchimedean W d → LRep nonarchimedean W d} {χ : Weight n}

theorem zero (h : TemperedL (X 0).2) : TemperedOppositeAt X D 0 :=
  ⟨h, fun hn => False.elim (hn rfl)⟩

private theorem both {A B : LRep nonarchimedean W m}
    (ha : X χ = ⟨_,A⟩) (hb : X (-χ) = ⟨_,B⟩) (ht : TemperedL A) (hu : TemperedL B)
    (he : lClassOf B = lClassOf (D _ A)) (hf : lClassOf A = lClassOf (D _ B)) :
    TemperedOppositeAt X D χ ∧ TemperedOppositeAt X D (-χ) := by
  unfold TemperedOppositeAt
  rw [neg_neg, ha, hb]
  exact ⟨⟨ht, fun _ => ⟨B,rfl,he⟩⟩,⟨hu, fun _ => ⟨A,rfl,hf⟩⟩⟩

theorem ordinary {A B : LRep nonarchimedean W m}
    (ha : X χ = ⟨_,A⟩) (hb : X (-χ) = ⟨_,B⟩) (ht : TemperedL A)
    (he : lClassOf B = lClassOf (dualL A)) :
    TemperedOppositeAt X (fun _ => dualL) χ ∧ TemperedOppositeAt X (fun _ => dualL) (-χ) := by
  apply both ha hb ht (of_class (TemperedStandardBlocks.dual ht) he) he
  have h : dualL (dualL A) = A := by
    apply Subtype.ext
    ext x : 1
    exact GeneralLinear.inverseTranspose_involutive _ _ _
  exact (congrArg lClassOf h).symm.trans (congrArg dualLClass he.symm)

theorem of_axes {L : Levi k n} (hz : TemperedL (X 0).2)
    (ha : ∀ i, let χ := restrict L (axis i)
               χ ≠ 0 → TemperedOppositeAt X D χ ∧ TemperedOppositeAt X D (-χ)) :
    TemperedOppositeBlocks L X D := by
  intro χ hχ
  by_cases hn : χ = 0
  · subst χ
    exact zero hz
  simp only [standardWeights, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and, map_neg] at hχ
  rcases hχ with h | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact False.elim (hn h)
  · exact (ha i hn).1
  · exact (ha i (neg_ne_zero.mp hn)).2

theorem tempered {L : Levi k n} (h : TemperedOppositeBlocks L X D) :
    TemperedStandardBlocks L X := fun χ hχ => (h χ hχ).1

open Tower
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

theorem unitary (s : QuadraticWeilLift F E)
    {Y : Weight n → Σ d : ℕ, LRep nonarchimedean (weilSubgroup F E) d}
    {A B : LRep nonarchimedean (weilSubgroup F E) m}
    (ha : Y χ = ⟨_,A⟩) (hb : Y (-χ) = ⟨_,B⟩) (ht : TemperedL A)
    (he : lClassOf B = lClassOf (dualL (s.conjugateL A))) :
    TemperedOppositeAt Y (fun _ Z => dualL (s.conjugateL Z)) χ ∧
    TemperedOppositeAt Y (fun _ Z => dualL (s.conjugateL Z)) (-χ) := by
  have hc : TemperedL (s.conjugateL A) := by
    apply (show IsCompact (closure (Set.range (lWeil A.val))) from ht).closure_of_subset
    rintro _ ⟨w,rfl⟩
    exact subset_closure (Set.mem_range_self (s.action w))
  apply both ha hb ht (of_class (TemperedStandardBlocks.dual hc) he) he
  have h₁ : lClassOf (s.conjugateL (dualL (s.conjugateL A))) = lClassOf (s.conjugateL B) := by
    obtain ⟨g,hg⟩ : ∃ g : ComplexGL m, ∀ x, g * (dualL (s.conjugateL A)).val x = B.val x * g :=
      Quotient.exact he.symm
    exact Quotient.sound ⟨g, fun x => hg (s.action x.1,x.2)⟩
  refine Eq.trans ?_ (congrArg dualLClass h₁)
  change lClassOf A = lClassOf (dualL (s.conjugateL (dualL (s.conjugateL A))))
  apply Eq.symm
  apply Quotient.sound
  refine ⟨A.val (s.square,1), ?_⟩
  rintro ⟨w,d⟩
  let t := GeneralLinear.inverseTranspose m ℂ
  change A.val (s.square,1) * t (t (A.val (s.action (s.action w),d))) =
    A.val (w,d) * A.val (s.square,1)
  rw [show ∀ g, t (t g) = g from GeneralLinear.inverseTranspose_involutive _ _,
    s.action_action, ← map_mul, ← map_mul]
  simp [mul_assoc]

variable {pair : Weight n → Pair.{u,v} F (baseExtension F)}
    (C : Conventions.{u,v} F (baseExtension F))
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)

theorem reflected {L : Levi k n} {Y : Weight n → Σ d : ℕ, LRep nonarchimedean (base F) d}
    (h : TemperedOppositeBlocks L Y (fun _ => dualL)) (hp : BlockPairs L Y pair) :
    ReflectedBlockPairs C L pair cont :=
  hp.reflected C cont (hp.conjugateDual h.tempered) (fun χ hχ => (h χ hχ).2)

theorem unitaryReflected {hd : Module.finrank F.Carrier E.field = 2} {s : base F}
    {hs : s ∉ sub F E} {r : ℕ} {L : Levi .linear n}
    {Y : Weight n → Σ d : ℕ, LRep nonarchimedean (weilSubgroup F E) d}
    (h : TemperedOppositeBlocks L Y (fun _ Z =>
      dualL ((⟨hd, s.val, hs⟩ : QuadraticWeilLift F E).conjugateL Z)))
    (hp : UnitaryBlockPairs hd s hs r L Y pair) : ReflectedBlockPairs C L pair cont :=
  hp.reflected C cont (hp.conjugateDual h.tempered) (fun χ hχ => (h χ hχ).2)

end TemperedOppositeBlocks
end Langlands.Endoscopy.GenericIntertwining.ArthurNormalization
