import Langlands.Covering.KazhdanPatterson.KPDescendingPairReducibility
import Langlands.Covering.KazhdanPatterson.KPComparisonWordSocle
import Langlands.Covering.KazhdanPatterson.LocalSplitSigmaCompact

/-! # The comparison word on a Kazhdan–Patterson cuspidal line -/

noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.CategoryTheory
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (inl projection projection_inl)
open Langlands.Classification (IsIrreducibleSocle)

attribute [local instance] trivialCoefficientAction

universe u

/-- The labels of the comparison word are pairwise distinct when `k < a`. -/
theorem reducibilityComparisonWord_injective {k : ℕ} {a : ℝ} (ha : (k : ℝ) < a) :
    Function.Injective (reducibilityComparisonWord k a) := by
  intro i j
  refine Fin.cases ?_ (fun i' => ?_) i <;> refine Fin.cases ?_ (fun j' => ?_) j
  · intro _; rfl
  · intro h
    rw [reducibilityComparisonWord_zero, reducibilityComparisonWord_succ] at h
    have : (0 : ℝ) ≤ j'.val := Nat.cast_nonneg _
    linarith
  · intro h
    rw [reducibilityComparisonWord_zero, reducibilityComparisonWord_succ] at h
    have : (0 : ℝ) ≤ i'.val := Nat.cast_nonneg _
    linarith
  · intro h
    rw [reducibilityComparisonWord_succ, reducibilityComparisonWord_succ] at h
    have h' : (i'.val : ℝ) = j'.val := by linarith
    exact congrArg Fin.succ (Fin.ext (by exact_mod_cast h'))

/-- Away from the first position, the label of the comparison word at position `i` is
`k + 1 - i`. -/
theorem reducibilityComparisonWord_of_ne_zero {k : ℕ} (a : ℝ) {i : Fin (k + 2)} (hi : i ≠ 0) :
    reducibilityComparisonWord k a i = (k : ℝ) + 1 - i.val := by
  simp [reducibilityComparisonWord, hi]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (D : ∀ s, LocalSplitData (projection
    ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))

set_option quotPrecheck false

local notation "KK" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "GG" => fun s =>
  (steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c)

/-- The comparison word `ρ ν ^ (s x_i)` on the cuspidal line of `ρ`, where `x_i` are the labels
`reducibilityComparisonWord k a` (`[a, k, …, 1, 0]`). -/
def comparisonWordFamily {r : ℕ} (ρ : KPFamilyRep (KK) H c ε D r) (s : ℝ) (k : ℕ) (a : ℝ) :
    Fin (k + 2) → KPFamilyRep (KK) H c ε D r :=
  fun i => kpLineTwist H hn hA c hc ψ ε D (s * reducibilityComparisonWord k a i) ρ

omit [NeZero n] in
/-- The twist `ρ ν ^ t` multiplies the action of a central element by the `t`-th power of the
normalized absolute value of its determinant. -/
theorem kpLineTwist_representation {r : ℕ} (t : ℝ) (ρ : KPFamilyRep (KK) H c ε D r)
    (g : ((GG) r).Extension) (v : ρ.obj) :
    letI := (D r).topology
    (kpLineTwist H hn hA c hc ψ ε D t ρ).obj.representation g v =
      (((LocalField.residueNormalizedAbsoluteValue F
        (GeneralLinear.determinant (projection ((GG) r) g) : F)) ^ t : ℝ) : ℂ) •
        ρ.obj.representation g v := rfl

/-- The `n`-th power of a lifted scalar acts on an irreducible genuine representation of the
Kazhdan–Patterson cover by a nonzero scalar. -/
theorem exists_coverScalarPower_scalar {r : ℕ} (ρ : KPFamilyRep (KK) H c ε D r)
    (hirr : letI := (D r).topology; ρ.obj.IsIrreducible) (a : Fˣ) :
    ∃ z₀ : ℂ, z₀ ≠ 0 ∧ letI := (D r).topology; ∀ v : ρ.obj,
      ρ.obj.representation (coverScalarPower ((GG) r) n a) v = z₀ • v := by
  let : TopologicalSpace ((GG) r).Extension := (D r).topology
  obtain ⟨χ, hχ⟩ := exists_centralCharacter_of_irreducible_localCover ((GG) r) (D r) ρ.obj hirr
  let z : Subgroup.center ((GG) r).Extension :=
    ⟨coverScalarPower ((GG) r) n a, coverScalarPower_mem_center ((GG) r) n hA a⟩
  exact ⟨(χ z : ℂ), (χ z).ne_zero, fun v => hχ z v⟩

omit [NeZero n] in
/-- On the comparison word, the `n`-th power of the lifted scalar `a` acts on the factor `i` by
`|a ^ (n r)| ^ (s x_i) · z₀`, where `z₀` is its scalar on `ρ`. -/
theorem comparisonWordFamily_coverScalarPower {r : ℕ} (ρ : KPFamilyRep (KK) H c ε D r)
    (s : ℝ) (k : ℕ) (a' : ℝ) (a : Fˣ) (z₀ : ℂ)
    (hz₀ : letI := (D r).topology; ∀ v : ρ.obj,
      ρ.obj.representation (coverScalarPower ((GG) r) n a) v = z₀ • v)
    (i : Fin (k + 2)) :
    letI := (D r).topology
    ∀ v : (comparisonWordFamily H hn hA c hc ψ ε D ρ s k a' i).obj,
      (comparisonWordFamily H hn hA c hc ψ ε D ρ s k a' i).obj.representation
          (coverScalarPower ((GG) r) n a) v =
        ((((LocalField.residueNormalizedAbsoluteValue F ((a : F) ^ (n * r))) ^
          (s * reducibilityComparisonWord k a' i) : ℝ) : ℂ) * z₀) • v := by
  let : TopologicalSpace ((GG) r).Extension := (D r).topology
  intro v
  have hdet : GeneralLinear.determinant (projection ((GG) r) (coverScalarPower ((GG) r) n a)) =
      a ^ (n * r) := by
    rw [projection_coverScalarPower, Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin,
      pow_mul]
  let w : ρ.obj := v
  change (((LocalField.residueNormalizedAbsoluteValue F
      (GeneralLinear.determinant (projection ((GG) r) (coverScalarPower ((GG) r) n a)) : F)) ^
        (s * reducibilityComparisonWord k a' i) : ℝ) : ℂ) •
      ρ.obj.representation (coverScalarPower ((GG) r) n a) w = _
  rw [hdet, hz₀ w, smul_smul, Units.val_pow_eq_pow_val]
  rfl

/-- The scalars of the comparison word are pairwise distinct when `k < a`, `s ≠ 0`, `z₀ ≠ 0` and
`0 < |a^(n r)| < 1`. -/
theorem comparisonWordScalar_injective {k : ℕ} {a' : ℝ} (ha' : (k : ℝ) < a') {s : ℝ} (hs : s ≠ 0)
    {b : ℝ} (hb0 : 0 < b) (hb1 : b < 1) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    Function.Injective (fun i : Fin (k + 2) =>
      ((b ^ (s * reducibilityComparisonWord k a' i) : ℝ) : ℂ) * z₀) := by
  intro i j hij
  have h1 : ((b ^ (s * reducibilityComparisonWord k a' i) : ℝ) : ℂ) =
      ((b ^ (s * reducibilityComparisonWord k a' j) : ℝ) : ℂ) :=
    mul_right_cancel₀ hz₀ hij
  have h2 : b ^ (s * reducibilityComparisonWord k a' i) =
      b ^ (s * reducibilityComparisonWord k a' j) := by exact_mod_cast h1
  have hlog : Real.log b ≠ 0 := by
    intro h0
    rcases Real.log_eq_zero.mp h0 with h | h | h <;> linarith
  have h3 := congrArg Real.log h2
  rw [Real.log_rpow hb0, Real.log_rpow hb0] at h3
  have h4 : s * reducibilityComparisonWord k a' i = s * reducibilityComparisonWord k a' j :=
    mul_right_cancel₀ hlog h3
  exact reducibilityComparisonWord_injective ha' (mul_left_cancel₀ hs h4)

include hH hψ in
/-- **Consecutive pairs of the comparison word.** If some metaplectic tensor product of
`(ρ, ρ ν ^ s)` on the shape `(r, r)` has reducible normalized induction, then for `1 ≤ p ≤ k` some
metaplectic tensor product of the consecutive factors `(lam p, lam (p+1))` of the comparison word,
on the uniform two-block shape, has reducible normalized induction. -/
theorem comparisonWordFamily_hasReducible_adjacent {r : ℕ} (h : 0 < r)
    (ρ : KPFamilyRep (KK) H c ε D r) (hirr : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal ((GG) r) (D r) hn ρ.obj.representation)
    (s : ℝ) (k : ℕ) (a : ℝ)
    (hred : HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h ρ
        (kpLineTwist H hn hA c hc ψ ε D s ρ)))
    (p : ℕ) (hp : p + 1 < k + 2) (hp0 : 0 < p) :
    HasReducibleTensorInduction (KK) hn H c ε D hA (BlockShape.uniform 2 r h) Nat.zero_lt_two
      (fun j => comparisonWordFamily H hn hA c hc ψ ε D ρ s k a
        ⟨p + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩) := by
  have hdesc := hasReducibleTensorInduction_descending hζ H hH hn hA c hc ψ hψ ε D h ρ hirr hq s
    (s * ((k : ℝ) - p)) hred
  refine HasReducibleTensorInduction.uniformTwo_of_twoBlocks (KK) hn H c ε D hA h _ _ _ ?_ ?_ hdesc
  · change kpLineTwist H hn hA c hc ψ ε D (s * reducibilityComparisonWord k a ⟨p + 0, _⟩) ρ = _
    have hne : (⟨p + 0, by omega⟩ : Fin (k + 2)) ≠ 0 := by
      intro h0
      have := congrArg Fin.val h0
      simp at this
      omega
    rw [reducibilityComparisonWord_of_ne_zero a hne]
    congr 1
    push_cast
    ring
  · change kpLineTwist H hn hA c hc ψ ε D (s * reducibilityComparisonWord k a ⟨p + 1, _⟩) ρ = _
    have hne : (⟨p + 1, hp⟩ : Fin (k + 2)) ≠ 0 := by
      intro h0
      have := congrArg Fin.val h0
      simp at this
    rw [reducibilityComparisonWord_of_ne_zero a hne]
    congr 1
    push_cast
    ring

include hH hψ in
/-- **The extreme pair of the comparison word.** If some metaplectic tensor product of
`(ρ, ρ ν ^ s')` on the shape `(r, r)` has reducible normalized induction and `s' = s a`, then
some metaplectic tensor product of `(lam 0, lam (k+1)) = (ρ ν ^ (s a), ρ)`, read through the
reordering `reducibilityComparisonReorder k`, on the uniform two-block shape, has reducible
normalized induction. -/
theorem comparisonWordFamily_hasReducible_pair {r : ℕ} (h : 0 < r)
    (ρ : KPFamilyRep (KK) H c ε D r) (hirr : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal ((GG) r) (D r) hn ρ.obj.representation)
    (s s' : ℝ) (k : ℕ) (a : ℝ) (hs' : s' = s * a)
    (hred' : HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h ρ
        (kpLineTwist H hn hA c hc ψ ε D s' ρ))) :
    HasReducibleTensorInduction (KK) hn H c ε D hA (BlockShape.uniform 2 r h) Nat.zero_lt_two
      (fun j => comparisonWordFamily H hn hA c hc ψ ε D ρ s k a
        (reducibilityComparisonReorder k
          ⟨k + j.val, by have := j.isLt; change j.val < 2 at this; omega⟩)) := by
  have hdesc := hasReducibleTensorInduction_descending hζ H hH hn hA c hc ψ hψ ε D h ρ hirr hq s'
    0 hred'
  refine HasReducibleTensorInduction.uniformTwo_of_twoBlocks (KK) hn H c ε D hA h _ _ _ ?_ ?_ hdesc
  · change kpLineTwist H hn hA c hc ψ ε D
      (s * reducibilityComparisonWord k a (reducibilityComparisonReorder k ⟨k, by omega⟩)) ρ = _
    rw [reducibilityComparisonReorder_apply_self, reducibilityComparisonWord_zero, hs', zero_add]
  · change kpLineTwist H hn hA c hc ψ ε D
      (s * reducibilityComparisonWord k a (reducibilityComparisonReorder k ⟨k + 1, by omega⟩)) ρ = _
    rw [reducibilityComparisonReorder_apply_last, reducibilityComparisonWord_last, mul_zero]

set_option maxHeartbeats 8000000 in
include hH hψ in
/-- **The socle of the comparison word on a cuspidal line.** Let `ρ` be an irreducible
quasicuspidal genuine representation of the Kazhdan–Patterson cover of rank `r`, let `0 < s`,
`k < a` and `s' = s a`, and suppose that some metaplectic tensor products of `(ρ, ρ ν ^ s)` and of
`(ρ, ρ ν ^ s')` on the shape `(r, r)` have reducible normalized induction. Let `τ` be any
metaplectic tensor product of the comparison word `comparisonWordFamily ρ s k a` on the uniform
covered Levi with `k + 2` blocks, and `A` its pullback. Then `A` has a regular central
character, its normalized induction to the whole cover has finite length and an irreducible
socle `V`, and every Jacquet profile of `V` is a comparison shuffle. -/
theorem comparisonWordFamily_exists_socle {r : ℕ} (h : 0 < r)
    (ρ : KPFamilyRep (KK) H c ε D r) (hirr : letI := (D r).topology; ρ.obj.IsIrreducible)
    (hq : letI := (D r).topology; IsKPQuasicuspidal ((GG) r) (D r) hn ρ.obj.representation)
    {s s' : ℝ} (hs : 0 < s) {k : ℕ} {a : ℝ} (hka : (k : ℝ) < a) (hs' : s' = s * a)
    (hred : HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h ρ
        (kpLineTwist H hn hA c hc ψ ε D s ρ)))
    (hred' : HasReducibleTensorInduction (KK) hn H c ε D hA (Shahidi.twoBlocks r r h h)
      Nat.zero_lt_two (twoBlocksFamily (T := fun s => KPFamilyRep (KK) H c ε D s) h h ρ
        (kpLineTwist H hn hA c hc ψ ε D s' ρ)))
    (b : Fˣ) (hb : LocalField.residueNormalizedAbsoluteValue F (b : F) < 1)
    (mτ : NormalizedTwoCocycle.MapData
      (blockLeviCocycle (BlockShape.uniform (k + 2) r h)
        (fun i => (KK) ((BlockShape.uniform (k + 2) r h).size i)) H c)
      ((GG) ((k + 2) * r)) (MonoidHom.id _) ((BlockShape.uniform (k + 2) r h).leviEmbedding F))
    (ωτ : Subgroup.center ((GG) ((k + 2) * r)).Extension →* ℂˣ)
    (τ : letI := (D ((k + 2) * r)).topology;
      GenuineSmoothRep.{u, u, u} (leviPreimageCoefficientInclusion
        (BlockShape.uniform (k + 2) r h) ((GG) ((k + 2) * r))) ε)
    (hτ : IsGenuineMetaplecticTensorProduct (BlockShape.uniform (k + 2) r h) n
      ((GG) ((k + 2) * r)) hn (D ((k + 2) * r)) ε
      (fun i => (KK) ((BlockShape.uniform (k + 2) r h).size i)) H c mτ hA
      (fun i => D ((BlockShape.uniform (k + 2) r h).size i)) (by change 0 < k + 2; omega)
      (comparisonWordFamily H hn hA c hc ψ ε D ρ s k a) ωτ τ) :
    letI : TopologicalSpace ((GG) ((k + 2) * r)).Extension := (D ((k + 2) * r)).topology
    let A := SmoothRep.pullback (kpShapeLeviEquiv ((GG) ((k + 2) * r)) (D ((k + 2) * r))
      (BlockShape.leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h))
      (kpRootShape_leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h))) τ.obj
    ∃ (χ : Subgroup.center (kpStandardLevi ((GG) ((k + 2) * r))
        (BlockShape.leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h))) →* ℂˣ)
      (V : SmoothRep.{0, u, u} ℂ (kpStandardLevi ((GG) ((k + 2) * r)) Finset.univ)),
      (∀ (t : Subgroup.center (kpStandardLevi ((GG) ((k + 2) * r))
          (BlockShape.leviRootSubsetEquiv ((k + 2) * r) (BlockShape.uniform (k + 2) r h))))
          (v : A), A.representation (t : kpStandardLevi _ _) v = (χ t : ℂ) • v) ∧
      IsKPUniformRegularCharacter h ((GG) ((k + 2) * r)) χ ∧
      ((kpLeviInduction ((GG) ((k + 2) * r)) (D ((k + 2) * r)) hn
        (Finset.subset_univ _)).obj A).HasFiniteLength ∧
      IsIrreducibleSocle ((kpLeviInduction ((GG) ((k + 2) * r)) (D ((k + 2) * r)) hn
        (Finset.subset_univ _)).obj A).representation V.representation ∧
      ∀ e : Equiv.Perm (Fin (k + 2)),
        HasKPUniformProfile h ((GG) ((k + 2) * r)) (D ((k + 2) * r)) hn A V e →
          IsReducibilityComparisonShuffle e := by
  let : TopologicalSpace ((GG) r).Extension := (D r).topology
  let lam := comparisonWordFamily H hn hA c hc ψ ε D ρ s k a
  obtain ⟨z₀, hz₀0, hz₀⟩ := exists_coverScalarPower_scalar H hn hA c hc ψ ε D ρ hirr b
  let base := LocalField.residueNormalizedAbsoluteValue F ((b : F) ^ (n * r))
  have hbase0 : 0 < base := by
    apply AbsoluteValue.pos
    exact pow_ne_zero _ b.ne_zero
  have hbase1 : base < 1 := by
    change LocalField.residueNormalizedAbsoluteValue F ((b : F) ^ (n * r)) < 1
    rw [AbsoluteValue.map_pow]
    have hnr : n * r ≠ 0 := Nat.mul_ne_zero (NeZero.ne n) (by omega)
    exact pow_lt_one₀ (AbsoluteValue.nonneg _ _) hb hnr
  let zf : Fin (k + 2) → ℂ := fun i =>
    ((base ^ (s * reducibilityComparisonWord k a i) : ℝ) : ℂ) * z₀
  have hzf : ∀ i, ∀ v : (lam i).obj, (lam i).obj.representation
      (coverScalarPower ((GG) r) n b) v = zf i • v := fun i =>
    comparisonWordFamily_coverScalarPower H hn hA c hc ψ ε D ρ s k a b z₀ hz₀ i
  have hzinj : Function.Injective zf :=
    comparisonWordScalar_injective hka hs.ne' hbase0 hbase1 hz₀0
  have hlam : ∀ i, (lam i).obj.IsIrreducible := fun i =>
    (kpRealPowerTwist_isIrreducible_iff (inl ((GG) r)) (projection ((GG) r))
      (D r).continuous_projection (projection_inl ((GG) r)) ε _ ρ).mpr hirr
  have hlamq : ∀ i, IsKPQuasicuspidal ((GG) r) (D r) hn (lam i).obj.representation := fun i =>
    (isKPQuasicuspidal_realPowerTwist_iff ((GG) r) (D r) hn _ ρ.obj.representation).mpr hq
  have hlamω : ∀ i, ∃ ω : Subgroup.center ((GG) r).Extension →* ℂˣ,
      ∀ (z : Subgroup.center ((GG) r).Extension) (v : (lam i).obj),
        (lam i).obj.representation (z : ((GG) r).Extension) v = (ω z : ℂ) • v := fun i =>
    exists_centralCharacter_of_irreducible_localCover ((GG) r) (D r) (lam i).obj (hlam i)
  exact exists_socle_isReducibilityComparisonShuffle hζ H hH hn hA c hc ψ hψ ε D h lam hlam hlamω
    hlamq b zf hzf hzinj
    (fun p hp hp0 => comparisonWordFamily_hasReducible_adjacent hζ H hH hn hA c hc ψ hψ ε D h ρ
      hirr hq s k a hred p hp hp0)
    (comparisonWordFamily_hasReducible_pair hζ H hH hn hA c hc ψ hψ ε D h ρ hirr hq s s' k a hs'
      hred')
    mτ ωτ τ hτ

end Langlands.KazhdanPatterson
