import Langlands.Geometry.Perverse.WeightSubquotients
import Langlands.Geometry.Perverse.GenericRankProof
import Langlands.Geometry.Perverse.OpenIntermediateProof
import Langlands.Geometry.Perverse.PerverseWeightBoundsProof
import Langlands.Geometry.Perverse.MixedSubquotientsProof
import WeilConjectures.DeligneLaumon.Reduction.MixedStalk
import WeilConjectures.WeilSheaf.StalkTensor
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Removing the error in subquotient weight estimates by repeated doubling -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open Filter Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj Topology

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

namespace WeightAmplification

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ι : PadicAlgCl ℓ →+* ℂ)

/-- The two estimates obtained directly by testing on affine étale schemes. -/
def OneSided (k : Type u) [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)] : Prop :=
  ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (A B : Heart ℓ X.left) (f : A ⟶ B) (w : ℝ),
    (Mono f → ArithmeticWeightLE ι w X B.obj → ArithmeticWeightLE ι w X A.obj) ∧
    (Epi f → ArithmeticWeightGE ι w X A.obj → ArithmeticWeightGE ι w X B.obj)

/-- The properties needed of an external square. Only its action on one arrow
at a time and the scaling of the two weight bounds enter the argument. -/
def Doubling (k : Type u) [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)] : Prop :=
  ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (A B : Heart ℓ X.left) (f : A ⟶ B),
    ∃ (Y : Over (Spec (.of k))) (_ : LocallyOfFiniteType Y.hom) (_ : QuasiCompact Y.hom)
      (_ : IsSeparated Y.hom) (C D : Heart ℓ Y.left) (g : C ⟶ D),
      (Mono f → Mono g) ∧ (Epi f → Epi g) ∧ ∀ v : ℝ,
        (ArithmeticWeightLE ι v X A.obj → ArithmeticWeightLE ι (2 * v) Y C.obj) ∧
        (ArithmeticWeightLE ι (2 * v) Y D.obj → ArithmeticWeightLE ι v X B.obj) ∧
        (ArithmeticWeightGE ι v X B.obj → ArithmeticWeightGE ι (2 * v) Y D.obj) ∧
        (ArithmeticWeightGE ι (2 * v) Y C.obj → ArithmeticWeightGE ι v X A.obj)

/-- The external square is needed only on arrows between mixed objects. -/
def DoublingMixed (k : Type u) [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)] : Prop :=
  ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (A B : Heart ℓ X.left) (f : A ⟶ B),
    ArithmeticMixed ι X A.obj → ArithmeticMixed ι X B.obj →
    ∃ (Y : Over (Spec (.of k))) (_ : LocallyOfFiniteType Y.hom) (_ : QuasiCompact Y.hom)
      (_ : IsSeparated Y.hom) (C D : Heart ℓ Y.left) (g : C ⟶ D),
      (Mono f → Mono g) ∧ (Epi f → Epi g) ∧ ∀ v : ℝ,
        (ArithmeticWeightLE ι v X A.obj → ArithmeticWeightLE ι (2 * v) Y C.obj) ∧
        (ArithmeticWeightLE ι (2 * v) Y D.obj → ArithmeticWeightLE ι v X B.obj) ∧
        (ArithmeticWeightGE ι v X B.obj → ArithmeticWeightGE ι (2 * v) Y D.obj) ∧
        (ArithmeticWeightGE ι (2 * v) Y C.obj → ArithmeticWeightGE ι v X A.obj)

lemma Doubling.mixed (h : Doubling ι k) : DoublingMixed ι k := by
  intro X _ _ _ A B f _ _
  exact h X A B f

private def Estimate (k : Type u) [Field k] [Fintype k] [Fact (ringChar k ≠ ℓ)] (d : ℝ) : Prop :=
  ∀ (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (A B : Heart ℓ X.left) (f : A ⟶ B) (w : ℝ),
    (Mono f → ArithmeticWeightGE ι w X B.obj → ArithmeticWeightGE ι (w - d) X A.obj) ∧
    (Epi f → ArithmeticWeightLE ι w X A.obj → ArithmeticWeightLE ι (w + d) X B.obj)

section

variable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom]

local instance : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
local instance : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
local instance : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›

private lemma lower_weaken {K : Db ℓ X.left} {w : ℝ} (h : ArithmeticWeightGE ι w X K) :
    ArithmeticWeightGE ι (w - 1) X K :=
  WeilComplex.IsMixedOfWeightsAtMost.mono_weight h (neg_le_neg (sub_le_self _ zero_le_one))

private lemma upper_weaken {K : Db ℓ X.left} {w : ℝ} (h : ArithmeticWeightLE ι w X K) :
    ArithmeticWeightLE ι (w + 1) X K :=
  WeilComplex.IsMixedOfWeightsAtMost.mono_weight h (le_add_of_nonneg_right zero_le_one)

private lemma lower_shift (w : ℝ) (K : Db ℓ X.left) (h : ArithmeticWeightGE ι w X K) :
    ArithmeticWeightGE ι (w - 1) X (K⟦(-1 : ℤ)⟧) := by
  have h' := (arithmeticWeightGE_shift_iff X ι w K (-1)).mpr h
  simpa only [Int.cast_neg, Int.cast_one, ← sub_eq_add_neg] using h'

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] [IsSeparated X.hom] in
private lemma first_of_rotation (P : ObjectProperty (Db ℓ X.left)) (hP : ExtensionStable P)
    (T : Triangle (Db ℓ X.left)) (hd : T ∈ distTriang _)
    (h₃ : P (T.obj₃⟦(-1 : ℤ)⟧)) (h₂ : P T.obj₂) : P T.obj₁ := by
  have := hP.2.1
  have := hP.2.2
  exact P.ext_of_isTriangulatedClosed₂ _ (inv_rot_of_distTriang _ hd) h₃ h₂

private lemma mono_triangle (T : Triangle (Db ℓ X.left)) (hd : T ∈ distTriang _)
    (w : ℝ) (h : ArithmeticWeightGE ι w X T.obj₂) (hv : ArithmeticWeightGE ι w X T.obj₃) :
    ArithmeticWeightGE ι (w - 1) X T.obj₁ := by
  exact first_of_rotation X (ArithmeticWeightGE ι (w - 1) X)
    ((arithmeticExtensions k ℓ X).2 ι (w - 1)).2.1 T hd
    (lower_shift ι X w _ hv) (lower_weaken ι X h)

private lemma mono_estimate (hs : OneSided ι k) {A B : Heart ℓ X.left} (f : A ⟶ B)
    (w : ℝ) (hf : Mono f) (h : ArithmeticWeightGE ι w X B.obj) :
    ArithmeticWeightGE ι (w - 1) X A.obj := by
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X.left X.hom
  have hc := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  have he : (ShortComplex.cokernelSequence f).ShortExact :=
    .mk' (ShortComplex.cokernelSequence_exact _) hf inferInstance
  obtain ⟨δ, hd⟩ := (heart_shortExact_iff ℓ hc _).mp he
  have hv := (hs X B (cokernel f) (cokernel.π f) w).2 inferInstance h
  exact mono_triangle ι X _ hd w h hv

private lemma epi_triangle (T : Triangle (Db ℓ X.left)) (hd : T ∈ distTriang _)
    (w : ℝ) (h : ArithmeticWeightLE ι w X T.obj₂) (hv : ArithmeticWeightLE ι w X T.obj₁) :
    ArithmeticWeightLE ι (w + 1) X T.obj₃ := by
  let P : ObjectProperty (Db ℓ X.left) := ArithmeticWeightLE ι (w + 1) X
  have : P.IsClosedUnderIsomorphisms := (arithmeticExtensions k ℓ X).2 ι (w + 1) |>.1.2.1
  have : P.IsTriangulatedClosed₂ := (arithmeticExtensions k ℓ X).2 ι (w + 1) |>.1.2.2
  have hd' := (arithmeticWeightLE_shift_iff X ι w _ 1).mpr hv
  rw [Int.cast_one] at hd'
  exact P.ext_of_isTriangulatedClosed₂ _ (rot_of_distTriang _ hd) (upper_weaken ι X h) hd'

private lemma epi_estimate (hs : OneSided ι k) {A B : Heart ℓ X.left} (f : A ⟶ B)
    (w : ℝ) (hf : Epi f) (h : ArithmeticWeightLE ι w X A.obj) :
    ArithmeticWeightLE ι (w + 1) X B.obj := by
  let := abelianMiddle k (.inl inferInstance) ℓ Fact.out X.left X.hom
  have hc := hasMiddleCut k (.inl inferInstance) ℓ Fact.out X.left X.hom 0
  have he : (ShortComplex.kernelSequence f).ShortExact :=
    .mk' (ShortComplex.kernelSequence_exact _) inferInstance hf
  obtain ⟨δ, hd⟩ := (heart_shortExact_iff ℓ hc _).mp he
  have hv := (hs X (kernel f) A (kernel.ι f) w).1 inferInstance h
  exact epi_triangle ι X _ hd w h hv

end

private lemma estimate_one (hs : OneSided ι k) : Estimate ι k 1 := by
  intro X _ _ _ A B f w
  exact ⟨mono_estimate ι X hs f w, epi_estimate ι X hs f w⟩

private lemma estimate_half (hs : DoublingMixed ι k) {d : ℝ} (hd : Estimate ι k d) :
    Estimate ι k (d / 2) := by
  intro X _ _ _ A B f w
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  constructor
  · intro hf hB
    have h₀ : ArithmeticMixed ι X B.obj :=
      ((mixedDual k ℓ ι X.left).1 ((weilRealization k ℓ X).obj B.obj)).mp ⟨-w, hB⟩
    obtain ⟨Y, _, _, _, C, D, g, hm, _, h⟩ := hs X A B f (h₀.of_mono f) h₀
    apply (h _).2.2.2
    rw [show 2 * (w - d / 2) = 2 * w - d by ring]
    exact (hd Y C D g (2 * w)).1 (hm hf) ((h w).2.2.1 hB)
  · intro hf hA
    have h₀ : ArithmeticMixed ι X A.obj := ⟨w, hA⟩
    obtain ⟨Y, _, _, _, C, D, g, _, he, h⟩ := hs X A B f h₀ (h₀.of_epi f)
    apply (h _).2.1
    rw [show 2 * (w + d / 2) = 2 * w + d by ring]
    exact (hd Y C D g (2 * w)).2 (he hf) ((h w).1 hA)

private lemma weilLimit {X : Scheme.{u}} [X.Over (Spec (.of k))]
    [LocallyOfFiniteType (X ↘ Spec (.of k))] [QuasiCompact (X ↘ Spec (.of k))]
    [IsSeparated (X ↘ Spec (.of k))] (K : WeilComplex k ℓ X) {v : ℕ → ℝ} {w : ℝ} (lim : Tendsto v atTop (𝓝 w))
    (h : ∀ n, K.IsMixedOfWeightsAtMost ι (v n)) : K.IsMixedOfWeightsAtMost ι w := by
  intro b
  apply (h 0 b).of_hasWeightsAtMost
  intro x α hα
  have hp : ((X ↘ Spec (.of k)).residueCard x.1 : ℝ) ≠ 0 := by
    exact_mod_cast (WeilSheaf.residueCard_pos (k₀ := k) x).ne'
  exact ge_of_tendsto' ((Real.continuousAt_const_rpow hp).tendsto.comp
    ((lim.add_const (b : ℝ)).div_const 2)) (fun n ↦ (h n b).hasWeightsAtMost x α hα)

private lemma dyadic (hs : OneSided ι k) (hd : DoublingMixed ι k) (n : ℕ) :
    Estimate ι k ((1 / 2 : ℝ) ^ n) := by
  induction n with
  | zero => simpa using estimate_one ι hs
  | succ n ih =>
    rw [pow_succ, mul_one_div]
    exact estimate_half ι hd ih

section

variable (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom]

local instance : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
local instance : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
local instance : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›

private lemma lower_limit (K : Db ℓ X.left) {w : ℝ} {v : ℕ → ℝ} (lim : Tendsto v atTop (𝓝 w))
    (h : ∀ n, ArithmeticWeightGE ι (v n) X K) : ArithmeticWeightGE ι w X K :=
  weilLimit ι (weilDual ((weilRealization k ℓ X).obj K)) lim.neg h

private lemma upper_limit (K : Db ℓ X.left) {w : ℝ} {v : ℕ → ℝ} (lim : Tendsto v atTop (𝓝 w))
    (h : ∀ n, ArithmeticWeightLE ι (v n) X K) : ArithmeticWeightLE ι w X K :=
  weilLimit ι ((weilRealization k ℓ X).obj K) lim h

end

theorem weightSubquotients_of_doublingMixed
    (h : ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
      (ι : PadicAlgCl ℓ →+* ℂ), OneSided ι k ∧ DoublingMixed ι k) :
    WeightSubquotientsStatement.{u} := by
  intro k _ _ ℓ _ _ ι w X _ _ _ A B f
  obtain ⟨hs, hd⟩ := h k ℓ ι
  have ht : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  constructor
  · intro hm
    refine ⟨(hs X A B f w).1 hm, fun hw ↦ ?_⟩
    have lim := ht.const_sub w
    rw [sub_zero] at lim
    exact lower_limit ι X A.obj lim
      (fun n ↦ (dyadic ι hs hd n X A B f w).1 hm hw)
  · intro he
    refine ⟨fun hw ↦ ?_, (hs X A B f w).2 he⟩
    have lim := ht.const_add w
    rw [add_zero] at lim
    exact upper_limit ι X B.obj lim
      (fun n ↦ (dyadic ι hs hd n X A B f w).2 he hw)

theorem weightSubquotients_of_doubling
    (h : ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
      (ι : PadicAlgCl ℓ →+* ℂ), OneSided ι k ∧ Doubling ι k) : WeightSubquotientsStatement.{u} := by
  apply weightSubquotients_of_doublingMixed
  intro k _ _ ℓ _ _ ι
  exact ⟨(h k ℓ ι).1, (h k ℓ ι).2.mixed ι⟩

end WeightAmplification

end Langlands.Geometry.Perverse
