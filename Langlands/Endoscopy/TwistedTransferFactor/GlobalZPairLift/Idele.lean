import Langlands.Endoscopy.TwistedTransferFactor.GlobalZPairLift.Character
import Langlands.Endoscopy.Rigid.Global.CompactIdeleImage
import Langlands.Global.PositiveRealIdeles
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Continuous character factorization on finite powers of a splitting group -/

noncomputable section
namespace Langlands.Endoscopy.TwistedTransferFactor.GlobalLift

open Langlands.Global Langlands.Endoscopy.Rigid.Global.LevelFirst
open scoped NNReal

private theorem continuous_root (n : ℕ) : Continuous (rootHom n) :=
  Units.isEmbedding_val₀.continuous_iff.mpr <|
    (NNReal.continuous_rpow_const (inv_nonneg.mpr (Nat.cast_nonneg n))).comp Units.continuous_val

variable (E : Type) [Field E] [NumberField E]

private def split : ℝ≥0ˣ →ₜ* IdeleClasses E :=
  (ideleClassMap E).comp ((PositiveRealIdeles.full E).comp
    ⟨rootHom (Module.finrank ℚ E), continuous_root _⟩)

private theorem split_value (x : ℝ≥0ˣ) : IdeleAbsoluteValue.ideleClass E (split E x) = x := by
  change IdeleAbsoluteValue.full E (PositiveRealIdeles.full E (rootHom _ x)) = x
  rw [PositiveRealIdeles.absoluteValue_full, pow_rootHom Module.finrank_pos.ne']

private theorem sigma_classes : SigmaCompactSpace (IdeleClasses E) := by
  let K := (IdeleAbsoluteValue.ideleClass E).toMonoidHom.ker
  have : CompactSpace K := isCompact_iff_compactSpace.mp (NormOneIdeleClass.isCompact_ker_ideleClass E)
  let f : K × ℝ≥0ˣ → IdeleClasses E := fun y => y.1.val * split E y.2
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).mul
    ((split E).continuous.comp continuous_snd)
  have hs : Function.Surjective f := by
    intro x
    let a := IdeleAbsoluteValue.ideleClass E x
    have h : x / split E a ∈ K := by
      change IdeleAbsoluteValue.ideleClass E (x / split E a) = 1
      rw [map_div, split_value]
      exact div_self' _
    exact ⟨(⟨_, h⟩, a), div_mul_cancel _ _⟩
  have : SecondCountableTopology ℝ≥0ˣ :=
    Units.isEmbedding_val₀.secondCountableTopology
  exact ⟨hs.range_eq ▸ isSigmaCompact_range hf⟩

/-- A continuous homomorphism to the positive reals kills compact subgroups. -/
private theorem compact_value {T : Type} [AddCommGroup T] [TopologicalSpace T]
    (K : AddSubgroup T) (hk : IsCompact (K : Set T)) (f : T →+ Additive ℝ≥0ˣ)
    (hf : Continuous f) (x : T) (hx : x ∈ K) : f x = 0 := by
  let v : T → ℝ≥0 := fun y => (f y).toMul.val
  have hv : Continuous v := Units.continuous_val.comp (show Continuous (fun y => (f y).toMul) from hf)
  obtain ⟨m, hm, hmax⟩ := hk.exists_isMaxOn ⟨0, K.zero_mem⟩ hv.continuousOn
  have hmul (y z : T) : v (y + z) = v y * v z := by simp [v]
  have he : v m = v (x + m) := by
    apply le_antisymm _ (hmax (K.add_mem hx hm))
    have h := hmax (K.add_mem (K.neg_mem hx) hm)
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ v x from bot_le)
    rwa [← hmul, ← hmul, add_neg_cancel_left] at h'
  rw [hmul] at he
  apply Additive.toMul.injective
  apply Units.ext
  exact mul_right_cancel₀ (f m).toMul.ne_zero (he.symm.trans (one_mul (v m)).symm)

variable {ι I : Type} [Finite ι] [AddCommGroup I]


section Split
variable {A : Type} [AddCommGroup A] (δ : A →+ Additive ℝ≥0ˣ)
  (s : Additive ℝ≥0ˣ →+ A)
local notation "X₀" => ι → A × I

private def degree (i : ι) : (X₀) →+ Additive ℝ≥0ˣ :=
  δ.comp
    ((AddMonoidHom.fst _ _).comp (Pi.evalAddMonoidHom _ i))

def discretePart : (X₀) →+ (ι → I) where
  toFun x i := (x i).2
  map_zero' := rfl
  map_add' _ _ := rfl

private def compactPart : AddSubgroup (X₀) where
  carrier := {x | discretePart x = 0 ∧ ∀ i, degree δ i x = 0}
  zero_mem' := by simp
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    simp [hx, hy, hx', hy']
  neg_mem' := by
    rintro x ⟨hx, hx'⟩
    simp [hx, hx']

variable [TopologicalSpace A] [TopologicalSpace I] [DiscreteTopology I]

omit [Finite ι] [DiscreteTopology I] in
private theorem compactPart_compact (hk : IsCompact (δ.ker : Set A)) : IsCompact (compactPart δ (ι := ι) (I := I) : Set (X₀)) := by
  let K := δ.ker
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let e : (ι → K) → (X₀) := fun a i => ((a i).val, 0)
  have hc : Continuous e := continuous_pi fun i =>
    (continuous_subtype_val.comp (continuous_apply i)).prodMk continuous_const
  have he : Set.range e = (compactPart δ (ι := ι) (I := I) : Set (X₀)) := by
    ext x
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨rfl, fun i => (a i).property⟩
    · rintro ⟨hx, hy⟩
      exact ⟨fun i => ⟨(x i).1, hy i⟩, funext fun i =>
        Prod.ext rfl (congrFun hx i).symm⟩
  rw [← he]
  exact isCompact_range hc

omit [Finite ι] [DiscreteTopology I] in
private theorem degree_continuous (hδ : Continuous δ) (i : ι) : Continuous (degree δ (I := I) i) :=
  hδ.comp (continuous_fst.comp (continuous_apply i))

private def retraction : (X₀) →+ (X₀) where
  toFun x i := ((x i).1 - s (degree δ i x), 0)
  map_zero' := by ext <;> simp
  map_add' := by
    intro x y
    funext i
    apply Prod.ext
    · simp only [Pi.add_apply, Prod.fst_add, map_add]
      abel
    · exact (zero_add _).symm

private def divide (n : ℕ) : (X₀) →+ (X₀) where
  toFun x i := (s ((rootHom n).toAdditive (degree δ i x)), 0)
  map_zero' := by ext <;> simp
  map_add' := by intro x y; funext i; simp [Prod.mk_add_mk]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- Factor a character through an operator `P` with closed image, satisfying
`P² = nP` for positive `n` and preserving the idèle-class summand. -/
private theorem split_factor [Countable I] [IsTopologicalAddGroup A] [T2Space A]
    [SigmaCompactSpace A] (hδ : Continuous δ) (hkδ : IsCompact (δ.ker : Set A))
    (hs : Continuous s) (hδs : ∀ a, δ (s a) = a) (P : (X₀) →+ (X₀)) (hp : Continuous P)
    (hc : IsClosed (Set.range P)) (n : ℕ) (hn : n ≠ 0)
    (hP : ∀ x : X₀, x ∈ Set.range P → P x = n • x)
    (hU : ∀ x : X₀, discretePart x = 0 → discretePart (P x) = 0)
    (f : (X₀) →+ Additive ℂˣ) (hf : Continuous f) (hfP : ∀ x, P x = 0 → f x = 0) :
    ∃ t : (X₀) →+ Additive ℂˣ, Continuous t ∧ ∀ x, t (P x) = f x := by
  let K : AddSubgroup (X₀) := compactPart δ
  have hk : IsCompact (K : Set (X₀)) := compactPart_compact δ hkδ
  have hPK (x : X₀) (hx : x ∈ K) : P x ∈ K :=
    ⟨hU x hx.1, fun i => compact_value K hk ((degree δ i).comp P)
      ((degree_continuous δ hδ i).comp hp) x hx⟩
  have hs' : Continuous (rootHom n).toAdditive := continuous_root n
  refine continuous_factor_character (X := X₀) (Y := ι → I) P hp hc K hk
    (retraction δ s (ι := ι) (I := I)) ?_ ?_ ?_ (discretePart (ι := ι) (I := I)) ?_
    (divide δ s (ι := ι) (I := I) n) ?_ ?_ f hf hfP
  · exact continuous_pi fun i => ((continuous_fst.comp (continuous_apply i)).sub
      (hs.comp (degree_continuous δ hδ i))).prodMk continuous_const
  · intro x
    refine ⟨rfl, fun i => ?_⟩
    change δ ((x i).1 - s (degree δ i x)) = 0
    rw [map_sub, hδs]
    exact sub_self _
  · intro x hx
    funext i
    apply Prod.ext
    · change (x i).1 - s (degree δ i x) = (x i).1
      rw [hx.2, map_zero, sub_zero]
    · exact (congrFun hx.1 i).symm
  · exact continuous_pi fun i => continuous_snd.comp (continuous_apply i)
  · exact continuous_pi fun i => (hs.comp (hs'.comp (degree_continuous δ hδ i))).prodMk continuous_const
  · intro x hx hd
    let y : X₀ := divide δ s n x
    have hy : discretePart y = 0 := rfl
    have hxy : x - n • y ∈ K := by
      refine ⟨by rw [map_sub, hd, map_nsmul, hy, smul_zero, sub_zero], fun i => ?_⟩
      rw [map_sub, map_nsmul, sub_eq_zero]
      change degree δ i x = n • δ (s ((rootHom n).toAdditive (degree δ i x)))
      rw [hδs]
      exact (congrArg Additive.ofMul (pow_rootHom hn (degree δ i x).toMul)).symm
    have h := hPK _ hxy
    rw [map_sub, map_nsmul, hP x hx, ← smul_sub] at h
    refine ⟨by rw [map_sub, hd, hU y hy, sub_zero], fun i => ?_⟩
    have he := h.2 i
    rw [map_nsmul] at he
    have he' : (degree δ i (x - P y)).toMul ^ n = 1 := he
    apply Additive.toMul.injective
    rw [← rootHom_pow hn (degree δ i (x - P y)).toMul, he', map_one]
    rfl

end Split

local notation "X₀" => ι → Additive (IdeleClasses E) × I

variable [TopologicalSpace I] [DiscreteTopology I]

set_option backward.isDefEq.respectTransparency false in
/-- The norm-one idèle classes and the positive-real section supply the compact
kernel and splitting used by `split_factor`. -/
theorem idele_factor [Countable I] (P : (X₀) →+ (X₀)) (hp : Continuous P)
    (hc : IsClosed (Set.range P)) (n : ℕ) (hn : n ≠ 0)
    (hP : ∀ x : X₀, x ∈ Set.range P → P x = n • x)
    (hU : ∀ x : X₀, discretePart x = 0 → discretePart (P x) = 0)
    (f : (X₀) →+ Additive ℂˣ) (hf : Continuous f) (hfP : ∀ x, P x = 0 → f x = 0) :
    ∃ t : (X₀) →+ Additive ℂˣ, Continuous t ∧ ∀ x, t (P x) = f x := by
  have : T2Space (Additive (IdeleClasses E)) := t2_ideleClasses E
  have : SigmaCompactSpace (Additive (IdeleClasses E)) := sigma_classes E
  let δ : Additive (IdeleClasses E) →+ Additive ℝ≥0ˣ :=
    (IdeleAbsoluteValue.ideleClass E).toMonoidHom.toAdditive
  let s : Additive ℝ≥0ˣ →+ Additive (IdeleClasses E) := (split E).toMonoidHom.toAdditive
  refine split_factor (ι := ι) (I := I) (A := Additive (IdeleClasses E)) δ s
    ?_ ?_ ?_ ?_ P hp hc n hn hP hU f hf hfP
  · exact (IdeleAbsoluteValue.ideleClass E).continuous
  · exact NormOneIdeleClass.isCompact_ker_ideleClass E
  · exact (split E).continuous
  · exact fun x => congrArg Additive.ofMul (split_value E x.toMul)

end Langlands.Endoscopy.TwistedTransferFactor.GlobalLift
