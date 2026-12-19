import Langlands.Endoscopy.TwistedGL.PinnedMeasureStatement
import Langlands.Endoscopy.PinnedTwist
import Langlands.Representation.NormalizedIntertwining.UnnormalizedQuotientMeasure
import Langlands.Group.GL.BlockShapeLabels
import Langlands.Representation.CuspidalSupport.BlockPermutation

/-! # Transport of the inversion measure by the pinned twist

This file proves `PinnedMeasureStatement` as `pinnedMeasure`. Conjugation by the longest
element carries block permutations of a shape to those of the reversed shape; the pinned
twist `θ` maps Tits lifts to Tits lifts and so the target radical of `(B, σ)` onto that of
`(B.reverse, thetaWeyl σ)`. The quotient homeomorphism is induced by `θ`. For the measures,
`m ↦ θ(m⁻¹)` acts on the inversion coordinates of `N_w` by reversing and transposing the
roots, applying `c` and antidiagonal signs, which preserves the product Haar measure; the
inversion `m ↦ m⁻¹` preserves the coordinate Haar measure of the unimodular group `N_w`.
-/

noncomputable section

namespace Langlands.Endoscopy.TwistedGL

open GeneralLinear Geometric NormalizedIntertwining MeasureTheory

universe u v
variable {n : ℕ}

/-! ### Reversal of block shapes and block permutations -/

section Combinatorics

private theorem thetaWeyl_apply (w : Equiv.Perm (Fin n)) (j : Fin n) :
    thetaWeyl w j = (w j.rev).rev :=
  rfl

private theorem thetaWeyl_rev (w : Equiv.Perm (Fin n)) (j : Fin n) :
    thetaWeyl w j.rev = (w j).rev := by
  rw [thetaWeyl_apply, Fin.rev_rev]

private theorem thetaWeyl_mul (a b : Equiv.Perm (Fin n)) :
    thetaWeyl (a * b) = thetaWeyl a * thetaWeyl b := by
  ext j
  simp only [Equiv.Perm.mul_apply, thetaWeyl_apply, Fin.rev_rev]

private theorem thetaWeyl_inv (a : Equiv.Perm (Fin n)) : thetaWeyl a⁻¹ = (thetaWeyl a)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← thetaWeyl_mul, inv_mul_cancel]
  ext j
  simp only [thetaWeyl_apply, Equiv.Perm.one_apply, Fin.rev_rev]

/-- Reversal exchanges inversions starting and ending at a given coordinate. -/
private theorem titsExponent_rev (w : Equiv.Perm (Fin n)) (j : Fin n) :
    titsExponent (thetaWeyl w) j.rev + (w j).val = titsExponent w j + j.val := by
  let s := Finset.univ.filter fun k => k < j
  let t := Finset.univ.filter fun k => w k < w j
  have hs : s.card = j.val := by
    rw [← Fin.card_Iio]
    exact Finset.card_equiv (Equiv.refl _) (by simp [s])
  have ht : t.card = (w j).val := by
    rw [← Fin.card_Iio]
    exact Finset.card_equiv w (by simp [t])
  have h₁ : titsExponent (thetaWeyl w) j.rev + (s ∩ t).card = s.card := by
    refine (congrArg₂ (· + ·) ?_ ?_).trans
      (s.card_filter_add_card_filter_not (fun k => w j < w k))
    · symm
      apply Finset.card_equiv Fin.revPerm
      intro k
      change _ ↔ k.rev ∈ _
      simp [s, thetaWeyl_rev, Fin.rev_lt_rev]
    · congr 1
      ext k
      simp only [s, t, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      exact and_congr_right fun hk => ⟨fun h => h.not_gt,
        fun h => lt_of_le_of_ne (le_of_not_gt h) (w.injective.ne hk.ne)⟩
  have h₂ : titsExponent w j + (s ∩ t).card = t.card := by
    refine (congrArg₂ (· + ·) ?_ ?_).trans
      (t.card_filter_add_card_filter_not (fun k => j < k))
    · simp only [t, titsExponent, Finset.filter_filter, and_comm]
    · congr 1
      ext k
      simp only [s, t, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [and_comm]
      exact and_congr_right fun hk => ⟨fun h => h.not_gt,
        fun h => lt_of_le_of_ne (le_of_not_gt h) (fun e => hk.ne (congrArg w e))⟩
  omega

/-- The offsets of a block in a shape and in its reverse fill the coordinates. -/
private theorem reverse_runOffset_add (C : BlockShape n) (i : Fin C.length) :
    C.reverse.runOffset i.rev.val + C.runOffset i.val + C.size i = n := by
  have h := C.runOffset_reverse_add i.rev.isLt.le
  rw [show C.length - i.rev.val = i.val + 1 by rw [Fin.val_rev]; omega,
    BlockShape.runOffset_succ, BlockShape.runSize, dite_eq_left i.isLt, Fin.eta] at h
  omega

private theorem rev_index (C : BlockShape n) (i : Fin C.length) (a : Fin (C.size i.rev)) :
    (C.reverse.index i a).rev = C.index i.rev a.rev := by
  have h := C.runOffset_reverse_add i.isLt.le
  rw [show C.length - i.val = i.rev.val + 1 by rw [Fin.val_rev]; omega,
    BlockShape.runOffset_succ, BlockShape.runSize, dite_eq_left i.rev.isLt, Fin.eta] at h
  apply Fin.ext
  change (C.reverse.indexEquiv ⟨i, a⟩).rev.val = (C.indexEquiv ⟨i.rev, a.rev⟩).val
  rw [Fin.val_rev, C.reverse.val_indexEquiv_eq i a, C.val_indexEquiv_eq i.rev a.rev, Fin.val_rev a]
  have ha := a.isLt
  omega

/-- Reversing a reordered shape reorders the reversed shape by the conjugated permutation. -/
private theorem permute_reverse (B : BlockShape n) (e : Equiv.Perm (Fin B.length)) :
    (B.permute e).reverse = B.reverse.permute (thetaWeyl e) := by
  have hs : ∀ i, B.size (e i.rev) = B.size (thetaWeyl e i).rev := fun i => by
    rw [thetaWeyl_apply, Fin.rev_rev]
  change BlockShape.mk B.length (fun i => B.size (e i.rev)) _ _ =
    BlockShape.mk B.length (fun i => B.size (thetaWeyl e i).rev) _ _
  have h : (fun i => B.size (e i.rev)) = fun i => B.size (thetaWeyl e i).rev := funext hs
  simp only [h]

/-- The value of a block permutation, read off from block offsets. -/
private theorem blockPermutation_val (C : BlockShape n) (e : Equiv.Perm (Fin C.length))
    (k : Fin C.length) (a : ℕ) (ha : a < C.size (e k)) (y : Fin n)
    (hy : y.val = C.runOffset (e k).val + a) :
    (C.blockPermutation e y).val = (C.permute e).runOffset k.val + a := by
  have hy' : y = C.index (e k) ⟨a, ha⟩ := by
    apply Fin.ext
    rw [hy]
    exact (C.val_indexEquiv_eq (e k) ⟨a, ha⟩).symm
  subst hy'
  rw [BlockShape.blockPermutation_index]
  exact (C.permute e).val_indexEquiv_eq k ⟨a, ha⟩

/-- Conjugation by the longest element carries block permutations of a shape to those of
its reverse. -/
private theorem thetaWeyl_blockPermutation (B : BlockShape n) (e : Equiv.Perm (Fin B.length)) :
    thetaWeyl (B.blockPermutation e) = B.reverse.blockPermutation (thetaWeyl e) := by
  refine Equiv.ext fun y => Fin.ext ?_
  obtain ⟨⟨m, a⟩, hm⟩ := B.indexEquiv.surjective y.rev
  obtain ⟨j, rfl⟩ : ∃ j, e j.rev = m := ⟨(e.symm m).rev, by rw [Fin.rev_rev, e.apply_symm_apply]⟩
  have ha := a.isLt
  have hyrev : y.rev.val = B.runOffset (e j.rev).val + a.val := by
    rw [← hm]
    exact B.val_indexEquiv_eq _ _
  have hy := y.isLt
  have hyr : y.rev.val = n - 1 - y.val := by rw [Fin.val_rev]; omega
  have hk' := reverse_runOffset_add B (e j.rev)
  have hj' : (B.permute e).reverse.runOffset j.val + (B.permute e).runOffset j.rev.val +
      B.size (e j.rev) = n := by
    have h := (B.permute e).runOffset_reverse_add j.isLt.le
    rw [show (B.permute e).length - j.val = j.rev.val + 1 by
        change B.length - j.val = _; rw [Fin.val_rev]; omega,
      BlockShape.runOffset_succ, BlockShape.runSize,
      dite_eq_left (show j.rev.val < (B.permute e).length from j.rev.isLt), ← add_assoc] at h
    exact h
  have hleft := blockPermutation_val B e j.rev a.val ha y.rev hyrev
  have hright := blockPermutation_val B.reverse (thetaWeyl e) j (B.size (e j.rev) - 1 - a.val)
    (by
      show _ < B.size ((e j.rev).rev.rev)
      rw [Fin.rev_rev]
      omega)
    y (by
      show y.val = B.reverse.runOffset ((e j.rev).rev).val + _
      omega)
  rw [← permute_reverse] at hright
  change ((B.blockPermutation e) y.rev).rev.val = _
  rw [Fin.val_rev, hleft, hright]
  omega

end Combinatorics

/-! ### The pinned twist on Tits lifts and radicals -/

section Signed

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {K : Type v} [Field K] [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier)
  (hc : c * c = 1)

private theorem titsLift_entry (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    titsLift F w i j = if w j = i then (-1 : F.Carrier) ^ titsExponent w j else 0 := by
  change ((permutation n F.Carrier w).val *
    Matrix.diagonal (fun j => (-1 : F.Carrier) ^ titsExponent w j)) i j = _
  rw [Matrix.mul_diagonal]
  change permutation n F.Carrier w i j * _ = _
  rw [permutation_entry]
  split <;> simp

private theorem inverseTranspose_titsLift (w : Equiv.Perm (Fin n)) :
    inverseTranspose n F.Carrier (titsLift F w) = titsLift F w := by
  rw [titsLift, map_mul, inverseTranspose_permutation]
  congr 1
  apply Units.ext
  exact Matrix.diagonal_transpose _

/-- The antidiagonal signs give the change in the Tits sign after diagram reversal. -/
private theorem glTwist_titsLift (w : Equiv.Perm (Fin n)) :
    glTwist c n hc (titsLift F w) = titsLift F (thetaWeyl w) := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  obtain ⟨i, rfl⟩ := Fin.rev_surjective i
  obtain ⟨j, rfl⟩ := Fin.rev_surjective j
  rw [glTwist_entry, Fin.rev_rev, Fin.rev_rev, ← inverseTranspose_entry,
    inverseTranspose_titsLift, titsLift_entry, titsLift_entry, thetaWeyl_rev]
  simp only [Fin.rev_inj]
  split
  · next h =>
    subst i
    have hsign : (w j).rev.val + j.rev.val + titsExponent w j =
        titsExponent (thetaWeyl w) j.rev + (j.rev.val + j.rev.val) := by
      have := titsExponent_rev w j
      rw [Fin.val_rev, Fin.val_rev]
      omega
    rw [map_pow, map_neg, map_one, ← pow_add, ← pow_add, hsign, pow_add,
      pow_add, ← mul_pow, neg_one_mul, neg_neg, one_pow, mul_one]
  · rw [map_zero, mul_zero]

end Signed

section Standard

variable {E : Type u} [Field E] {K : Type v} [Field K] [Algebra K E]
  (c : E ≃ₐ[K] E) (hc : c * c = 1)

private theorem map_reverse (H : BlockShape n → Subgroup (GeneralLinear n E))
    (h : ∀ C g, g ∈ H C → glTwist c n hc g ∈ H C.reverse) (C : BlockShape n) :
    (H C).map (glTwist c n hc).toMonoidHom = H C.reverse := by
  have hrev : C.reverse.reverse = C := by
    cases C
    simp only [BlockShape.reverse, Fin.rev_rev]
  ext g
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact h C x hx
  · intro hg
    exact ⟨glTwist c n hc g, hrev ▸ h C.reverse g hg, glTwist_glTwist c n hc g⟩

private theorem glTwist_mem_parabolic (C : BlockShape n) (g : GeneralLinear n E)
    (hg : g ∈ C.parabolic E) : glTwist c n hc g ∈ C.reverse.parabolic E := by
  apply (C.reverse.mem_parabolic_iff E _).mpr
  intro i j a b hij
  erw [glTwist_entry, rev_index C j b, rev_index C i a,
    (C.mem_parabolic_iff E _).mp ((C.parabolic E).inv_mem hg) j.rev i.rev b.rev a.rev
      (Fin.rev_lt_rev.mpr hij), map_zero, mul_zero]

private theorem glTwist_map_unipotentSubgroup (C : BlockShape n) :
    (C.unipotentSubgroup E).map (glTwist c n hc).toMonoidHom =
      C.reverse.unipotentSubgroup E := by
  refine map_reverse c hc (fun D => D.unipotentSubgroup E) ?_ C
  intro D g hg
  refine (D.reverse.mem_unipotentSubgroup_iff E _).mpr
    ⟨glTwist_mem_parabolic c hc D g ((D.mem_unipotentSubgroup_iff E _).mp hg).1, ?_⟩
  intro i a b
  have hd := ((D.mem_unipotentSubgroup_iff E _).mp ((D.unipotentSubgroup E).inv_mem hg)).2
  erw [glTwist_entry, rev_index D i b, rev_index D i a, hd i.rev b.rev a.rev]
  by_cases he : a = b
  · subst b
    erw [ite_eq_left rfl, ite_eq_left rfl, map_one, mul_one, ← mul_pow,
      neg_one_mul, neg_neg, one_pow]
  · erw [ite_eq_right (mt Fin.rev_inj.mp (Ne.symm he)), ite_eq_right he, map_zero, mul_zero]

end Standard

/-! ### Haar measures fixed by continuous involutions -/

section Involution

open scoped ENNReal NNReal

/-- In a locally compact second countable group, a continuous involution carrying a Haar
measure to a left-invariant measure preserves it: the image is a multiple `c • μ` of `μ`,
applying the involution twice gives `c ^ 2 = 1`. -/
@[to_additive addMap_involution_eq_self
/-- In a locally compact second countable additive group, a continuous involution carrying an
additive Haar measure to an additively left-invariant measure preserves it. -/]
private theorem map_involution_eq_self {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure] (h : G ≃ₜ G)
    (hh : ∀ x, h (h x) = x) [(μ.map h).IsMulLeftInvariant] : μ.map h = μ := by
  have : IsFiniteMeasureOnCompacts (μ.map h) := Measure.IsFiniteMeasureOnCompacts.map μ h
  let c : ℝ≥0∞ := Measure.haarScalarFactor (μ.map h) μ
  have hc : μ.map h = c • μ := Measure.isMulLeftInvariant_eq_smul (μ.map h) μ
  have hhh : (μ.map h).map h = μ := by
    rw [Measure.map_map h.continuous.measurable h.continuous.measurable]
    have hid : (h ∘ h : G → G) = id := funext hh
    rw [hid, Measure.map_id]
  have μeq : μ = c ^ 2 • μ := by
    calc μ = (μ.map h).map h := hhh.symm
      _ = (c • μ).map h := by rw [← hc]
      _ = c • (μ.map h) := Measure.map_smul c h.continuous.measurable.aemeasurable
      _ = c ^ 2 • μ := by rw [hc, smul_smul, ← pow_two]
  have K : TopologicalSpace.PositiveCompacts G := Classical.arbitrary _
  have hK : c ^ 2 * μ K = 1 ^ 2 * μ K := by
    conv_rhs => rw [μeq]
    simp
  have hc2 : c ^ 2 = 1 ^ 2 :=
    (ENNReal.mul_left_inj (Measure.measure_pos_of_nonempty_interior _ K.interior_nonempty).ne'
      K.isCompact.measure_lt_top.ne).1 hK
  have hc1 : c = 1 := (ENNReal.pow_right_strictMono two_ne_zero).injective hc2
  rw [hc, hc1, one_smul]

end Involution

/-! ### The target radicals -/

section Radicals

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
  {K : Type v} [Field K] [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier)
  (hc : c * c = 1)

private theorem thetaWeyl_weyl (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    thetaWeyl (B.blockPermutation σ⁻¹) = B.reverse.blockPermutation (thetaWeyl σ)⁻¹ :=
  (thetaWeyl_blockPermutation B σ⁻¹).trans (congrArg B.reverse.blockPermutation (thetaWeyl_inv σ))

private theorem glTwist_weylRepresentative (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    glTwist c n hc (weylRepresentative (F := F) B σ) =
      weylRepresentative (F := F) B.reverse (thetaWeyl σ) := by
  rw [weylRepresentative, weylRepresentative, glTwist_titsLift, thetaWeyl_weyl]

private theorem permutedShape_reverse (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    (permutedShape B σ).reverse = permutedShape B.reverse (thetaWeyl σ) := by
  change (B.permute σ⁻¹).reverse = B.reverse.permute (thetaWeyl σ)⁻¹
  exact (permute_reverse B σ⁻¹).trans (congrArg B.reverse.permute (thetaWeyl_inv σ))

private theorem glTwist_map_targetRadical (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    (targetRadical F B σ).map (glTwist c n hc).toMonoidHom =
      targetRadical F B.reverse (thetaWeyl σ) := by
  unfold targetRadical
  rw [Subgroup.map_map]
  have hcomm : (glTwist c n hc).toMonoidHom.comp
      (MulAut.conj (weylRepresentative (F := F) B σ)⁻¹).toMonoidHom =
      (MulAut.conj (weylRepresentative (F := F) B.reverse (thetaWeyl σ))⁻¹).toMonoidHom.comp
        (glTwist c n hc).toMonoidHom := by
    refine MonoidHom.ext fun g => ?_
    change glTwist c n hc ((weylRepresentative (F := F) B σ)⁻¹ * g *
        (weylRepresentative (F := F) B σ)⁻¹⁻¹) =
      (weylRepresentative (F := F) B.reverse (thetaWeyl σ))⁻¹ * glTwist c n hc g *
        (weylRepresentative (F := F) B.reverse (thetaWeyl σ))⁻¹⁻¹
    simp only [map_mul, map_inv, glTwist_weylRepresentative]
  rw [hcomm, ← Subgroup.map_map, glTwist_map_unipotentSubgroup, permutedShape_reverse]

private theorem glTwist_mem_map_iff {E : Type u} [Field E] [Algebra K E] (c : E ≃ₐ[K] E)
    (hc : c * c = 1) (H : Subgroup (GeneralLinear n E)) (g : GeneralLinear n E) :
    glTwist c n hc g ∈ H.map (glTwist c n hc).toMonoidHom ↔ g ∈ H := by
  rw [Subgroup.mem_map_equiv, MulEquiv.symm_apply_apply]

private theorem glTwist_mem_targetRadical (B : BlockShape n) (σ : Equiv.Perm (Fin B.length))
    {g : GeneralLinear n F.Carrier} (hg : g ∈ targetRadical F B σ) :
    glTwist c n hc g ∈ targetRadical F B.reverse (thetaWeyl σ) := by
  rw [← glTwist_map_targetRadical F c hc B σ]
  exact Subgroup.mem_map_of_mem _ hg

private theorem glTwist_mem_targetRadical_reverse (B : BlockShape n)
    (σ : Equiv.Perm (Fin B.length)) {g : GeneralLinear n F.Carrier}
    (hg : g ∈ targetRadical F B.reverse (thetaWeyl σ)) :
    glTwist c n hc g ∈ targetRadical F B σ := by
  rw [← glTwist_mem_map_iff c hc, glTwist_glTwist, glTwist_map_targetRadical F c hc B σ]
  exact hg

end Radicals

/-! ### The pinned twist on the inversion subgroups -/

section InversionSubgroup

variable {E : Type u} [Field E] {K : Type v} [Field K] [Algebra K E]
  (c : E ≃ₐ[K] E) (hc : c * c = 1)

private theorem isInversionRoot_thetaWeyl (w : Equiv.Perm (Fin n)) (i j : Fin n) :
    IsInversionRoot (thetaWeyl w) (i, j) ↔ IsInversionRoot w (j.rev, i.rev) := by
  change i < j ∧ (thetaWeyl w)⁻¹ j < (thetaWeyl w)⁻¹ i ↔ j.rev < i.rev ∧ w⁻¹ i.rev < w⁻¹ j.rev
  rw [← thetaWeyl_inv, thetaWeyl_apply, thetaWeyl_apply, Fin.rev_lt_rev, Fin.rev_lt_rev]

/-- The pinned twist carries `N_w = U₀ ∩ w U₀⁻ w⁻¹` into `N_{θ(w)}`. -/
private theorem glTwist_mem_inversionUnipotent {w w' : Equiv.Perm (Fin n)}
    (hw : thetaWeyl w = w') {g : GeneralLinear n E} (hg : g ∈ inversionUnipotent E w) :
    glTwist c n hc g ∈ inversionUnipotent E w' := by
  subst hw
  have hinv := mem_inversionUnipotent_iff.mp ((inversionUnipotent E w).inv_mem hg)
  refine mem_inversionUnipotent_iff.mpr
    ⟨glTwist_mem_upper c hc ⟨g, (mem_inversionUnipotent_iff.mp hg).1⟩, fun i j hij => ?_⟩
  rw [← thetaWeyl_inv, thetaWeyl_apply, thetaWeyl_apply, Fin.rev_lt_rev] at hij
  rw [glTwist_entry, hinv.2 j.rev i.rev hij, map_zero, mul_zero]

/-- The roots of `N_{θ(w)}` correspond to those of `N_w` by `(i, j) ↦ (j.rev, i.rev)`. -/
private def rootReversal (w : Equiv.Perm (Fin n)) :
    InversionRoot (thetaWeyl w) ≃ InversionRoot w where
  toFun r := ⟨(r.1.2.rev, r.1.1.rev), (isInversionRoot_thetaWeyl w r.1.1 r.1.2).mp r.2⟩
  invFun s := ⟨(s.1.2.rev, s.1.1.rev),
    (isInversionRoot_thetaWeyl w _ _).mpr (by simpa only [Fin.rev_rev] using s.2)⟩
  left_inv r := Subtype.ext (Prod.ext (Fin.rev_rev _) (Fin.rev_rev _))
  right_inv s := Subtype.ext (Prod.ext (Fin.rev_rev _) (Fin.rev_rev _))

end InversionSubgroup

/-! ### Measures -/

section Measures

open _root_.Topology Plancherel.StandardIntertwining

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

local instance pinnedFieldTopology : TopologicalSpace F.Carrier :=
  F.canonicalTopologicalData.topology
local instance pinnedFieldValuativeRel : ValuativeRel F.Carrier :=
  F.canonicalTopologicalData.valuativeRel
local instance pinnedFieldLocal : IsNonarchimedeanLocalField F.Carrier :=
  F.canonicalTopologicalData.localField
local instance pinnedFieldTopologicalRing : IsTopologicalRing F.Carrier :=
  isTopologicalRing F.canonicalTopologicalData
local instance pinnedFieldT2 : T2Space F.Carrier :=
  F.canonicalTopologicalData.fieldT2
local instance pinnedFieldSecondCountable : SecondCountableTopology F.Carrier :=
  LocalFieldTopology.secondCountableTopology F.Carrier

variable {K : Type v} [Field K] [Algebra K F.Carrier] (c : F.Carrier ≃ₐ[K] F.Carrier)
  (hc : c * c = 1) (hcont : Continuous c)

include hc hcont in
/-- `x ↦ s c(x)` preserves every additive Haar measure when `s² = 1` and `c(s) = s`. -/
private theorem measurePreserving_signTwist [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] (s : F.Carrier) (hs : s * s = 1)
    (hcs : c s = s) : MeasurePreserving (fun x => s * c x) μ μ := by
  have hcc (x : F.Carrier) : c (c x) = x := by
    rw [← AlgEquiv.mul_apply, hc, AlgEquiv.one_apply]
  have hinv (x : F.Carrier) : s * c (s * c x) = x := by
    rw [map_mul, hcs, hcc, ← mul_assoc, hs, one_mul]
  let h : F.Carrier ≃ₜ F.Carrier :=
    { toFun := fun x => s * c x
      invFun := fun x => s * c x
      left_inv := hinv
      right_inv := hinv
      continuous_toFun := continuous_const.mul hcont
      continuous_invFun := continuous_const.mul hcont }
  let f : F.Carrier →ₙ+ F.Carrier :=
    { toFun := fun x => s * c x
      map_add' := fun x y => by rw [map_add, mul_add] }
  have : (μ.map h).IsAddLeftInvariant :=
    isAddLeftInvariant_map f (continuous_const.mul hcont).measurable h.surjective
  exact ⟨h.continuous.measurable, addMap_involution_eq_self μ h hinv⟩

private theorem sign_mul_self (a b : ℕ) :
    ((-1 : F.Carrier) ^ a * (-1) ^ b) * ((-1) ^ a * (-1) ^ b) = 1 := by
  rw [mul_mul_mul_comm, ← mul_pow, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_pow, one_mul]

/-- The product of copies of an additive Haar measure, read through the inversion
coordinates, is a Haar measure on `N_w`. -/
private theorem isHaarMeasure_coordinates [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] (w : Equiv.Perm (Fin n))
    [MeasurableSpace (inversionUnipotent F.Carrier w)]
    [BorelSpace (inversionUnipotent F.Carrier w)] :
    (Measure.map (inversionCoordinates w).symm
      (Measure.pi fun _ : InversionRoot w => μ)).IsHaarMeasure := by
  have h₁ : IsFiniteMeasureOnCompacts (Measure.map (inversionCoordinates w).symm
      (Measure.pi fun _ : InversionRoot w => μ)) :=
    Measure.IsFiniteMeasureOnCompacts.map _ (inversionCoordinates w).symm
  have h₂ : (Measure.map (inversionCoordinates w).symm
      (Measure.pi fun _ : InversionRoot w => μ)).IsOpenPosMeasure :=
    (inversionCoordinates w).symm.continuous.isOpenPosMeasure_map
      (inversionCoordinates w).symm.surjective
  have h₃ : (Measure.map (inversionCoordinates w).symm
      (Measure.pi fun _ : InversionRoot w => μ)).IsMulLeftInvariant := by
    constructor
    intro a
    have hp := inversionCoordinates_mul_measurePreserving μ a
    rw [Measure.map_map (continuous_const_mul a).measurable
      (inversionCoordinates w).symm.continuous.measurable]
    have h : (fun x => a * x) ∘ (inversionCoordinates w).symm =
        (inversionCoordinates w).symm ∘
          (fun X => inversionCoordinates w (a * (inversionCoordinates w).symm X)) := by
      funext X
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
    rw [h, ← Measure.map_map (inversionCoordinates w).symm.continuous.measurable hp.measurable,
      hp.map_eq]
  exact Measure.IsHaarMeasure.mk (toIsFiniteMeasureOnCompacts := h₁) (toIsMulLeftInvariant := h₃)
    (toIsOpenPosMeasure := h₂)

/-- `N_w` is unimodular, so inversion preserves its coordinate Haar measure. -/
private theorem map_inv_coordinates [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] (w : Equiv.Perm (Fin n))
    [MeasurableSpace (inversionUnipotent F.Carrier w)]
    [BorelSpace (inversionUnipotent F.Carrier w)] :
    Measure.map (Homeomorph.inv (inversionUnipotent F.Carrier w))
        (Measure.map (inversionCoordinates w).symm (Measure.pi fun _ : InversionRoot w => μ)) =
      Measure.map (inversionCoordinates w).symm (Measure.pi fun _ : InversionRoot w => μ) := by
  have : LocallyCompactSpace (inversionUnipotent F.Carrier w) :=
    (inversionCoordinates w).isOpenEmbedding.locallyCompactSpace
  have : SecondCountableTopology (inversionUnipotent F.Carrier w) :=
    (inversionCoordinates w).isEmbedding.secondCountableTopology
  have := isHaarMeasure_coordinates F μ w
  have : (Measure.map (inversionCoordinates w).symm
      (Measure.pi fun _ : InversionRoot w => μ)).IsMulRightInvariant :=
    isMulRightInvariant_map_inversionCoordinates_symm μ w
  have : (Measure.map (Homeomorph.inv (inversionUnipotent F.Carrier w))
      (Measure.map (inversionCoordinates w).symm
        (Measure.pi fun _ : InversionRoot w => μ))).IsMulLeftInvariant :=
    inferInstanceAs (Measure.map (inversionCoordinates w).symm
      (Measure.pi fun _ : InversionRoot w => μ)).inv.IsMulLeftInvariant
  exact map_involution_eq_self _ _ inv_inv

/-- The pinned twist restricted to `N_w → N_{θ(w)}`. -/
private def twistInversion {w w' : Equiv.Perm (Fin n)} (hw : thetaWeyl w = w') :
    inversionUnipotent F.Carrier w →* inversionUnipotent F.Carrier w' where
  toFun g := ⟨glTwist c n hc g, glTwist_mem_inversionUnipotent c hc hw g.2⟩
  map_one' := Subtype.ext (map_one (glTwist c n hc))
  map_mul' a b := Subtype.ext (map_mul (glTwist c n hc) a.val b.val)

include hcont in
private theorem continuous_twistInversion {w w' : Equiv.Perm (Fin n)} (hw : thetaWeyl w = w') :
    Continuous (twistInversion F c hc hw) :=
  continuous_induced_rng.2 ((continuous_glTwist c n hc hcont).comp continuous_subtype_val)

/-- In coordinates, `m ↦ θ(m⁻¹)` reverses and transposes the roots, applies `c` and the
antidiagonal signs. -/
private theorem twistInversion_inv_coordinates (w : Equiv.Perm (Fin n))
    (X : InversionRoot w → F.Carrier) (r : InversionRoot (thetaWeyl w)) :
    inversionCoordinates (thetaWeyl w)
        (twistInversion F c hc rfl ((inversionCoordinates w).symm X)⁻¹) r =
      (-1) ^ r.1.1.val * (-1) ^ r.1.2.val * c (X (rootReversal w r)) := by
  rw [inversionCoordinates_apply]
  change glTwist c n hc ((((inversionCoordinates w).symm X)⁻¹ :
    inversionUnipotent F.Carrier w) : GeneralLinear n F.Carrier) r.1.1 r.1.2 = _
  rw [glTwist_entry, Subgroup.coe_inv, inv_inv, inversionCoordinates_symm_entry,
    dite_eq_left ((isInversionRoot_thetaWeyl w _ _).mp r.2)]
  rfl

include hcont in
/-- The pinned twist carries the coordinate Haar measure of `N_w` to that of `N_{θ(w)}`. -/
private theorem map_twistInversion [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (μ : Measure F.Carrier) [μ.IsAddHaarMeasure] {w w' : Equiv.Perm (Fin n)}
    (hw : thetaWeyl w = w')
    [MeasurableSpace (inversionUnipotent F.Carrier w)]
    [BorelSpace (inversionUnipotent F.Carrier w)]
    [MeasurableSpace (inversionUnipotent F.Carrier w')]
    [BorelSpace (inversionUnipotent F.Carrier w')] :
    Measure.map (twistInversion F c hc hw)
        (Measure.map (inversionCoordinates w).symm (Measure.pi fun _ : InversionRoot w => μ)) =
      Measure.map (inversionCoordinates w').symm (Measure.pi fun _ : InversionRoot w' => μ) := by
  subst hw
  have hinv := map_inv_coordinates F μ w
  have htw := continuous_twistInversion F c hc hcont (rfl : thetaWeyl w = thetaWeyl w)
  have hinvc : Continuous (Homeomorph.inv (inversionUnipotent F.Carrier w)) :=
    (Homeomorph.inv _).continuous
  have h₁ : Measure.map (twistInversion F c hc rfl)
      (Measure.map (inversionCoordinates w).symm (Measure.pi fun _ : InversionRoot w => μ)) =
      Measure.map (fun g => twistInversion F c hc rfl g⁻¹)
        (Measure.map (inversionCoordinates w).symm (Measure.pi fun _ : InversionRoot w => μ)) := by
    conv_lhs => rw [← hinv]
    rw [Measure.map_map htw.measurable hinvc.measurable]
    rfl
  have hm : Measurable fun g : inversionUnipotent F.Carrier w => twistInversion F c hc rfl g⁻¹ :=
    (htw.comp continuous_inv).measurable
  rw [h₁, Measure.map_map hm (inversionCoordinates w).symm.continuous.measurable]
  let Φ : (InversionRoot w → F.Carrier) → InversionRoot (thetaWeyl w) → F.Carrier :=
    fun X r => (-1) ^ r.1.1.val * (-1) ^ r.1.2.val * c (X (rootReversal w r))
  have hΦ : (fun g => twistInversion F c hc rfl g⁻¹) ∘ (inversionCoordinates w).symm =
      (inversionCoordinates (thetaWeyl w)).symm ∘ Φ := by
    funext X
    simp only [Function.comp_apply]
    rw [Homeomorph.eq_symm_apply]
    funext r
    exact twistInversion_inv_coordinates F c hc w X r
  have hsign (r : InversionRoot (thetaWeyl w)) : MeasurePreserving
      (fun x => ((-1 : F.Carrier) ^ r.1.1.val * (-1) ^ r.1.2.val) * c x) μ μ :=
    measurePreserving_signTwist F c hc hcont μ _ (sign_mul_self F _ _)
      (by rw [map_mul, map_pow, map_pow, map_neg, map_one])
  have hpi := measurePreserving_pi (fun _ : InversionRoot (thetaWeyl w) => μ) (fun _ => μ) hsign
  have harrow := measurePreserving_arrowCongr' (fun _ : InversionRoot w => μ)
    (fun _ : InversionRoot (thetaWeyl w) => μ) (rootReversal w).symm
    (MeasurableEquiv.refl F.Carrier) (fun _ => MeasurePreserving.id μ)
  have hΦmp : MeasurePreserving Φ (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) :=
    hpi.comp harrow
  rw [hΦ, ← Measure.map_map (inversionCoordinates (thetaWeyl w)).symm.continuous.measurable
    hΦmp.measurable, hΦmp.map_eq]

include hc hcont in
/-- The pinned twist as a homeomorphism `U' ≃ₜ V'` of target radicals. -/
private def radicalHomeomorph (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    targetRadical F B σ ≃ₜ targetRadical F B.reverse (thetaWeyl σ) where
  toFun x := ⟨glTwist c n hc x, glTwist_mem_targetRadical F c hc B σ x.2⟩
  invFun y := ⟨glTwist c n hc y, glTwist_mem_targetRadical_reverse F c hc B σ y.2⟩
  left_inv x := Subtype.ext (glTwist_glTwist c n hc x)
  right_inv y := Subtype.ext (glTwist_glTwist c n hc y)
  continuous_toFun :=
    ((continuous_glTwist c n hc hcont).comp continuous_subtype_val).subtype_mk _
  continuous_invFun :=
    ((continuous_glTwist c n hc hcont).comp continuous_subtype_val).subtype_mk _

include hc hcont in
/-- The homeomorphism `(U ∩ U') \ U' ≃ₜ (V ∩ V') \ V'` induced by the pinned twist. -/
private def quotientHomeomorph (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) :
    QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ) ≃ₜ
      QuotientSpace (U := B.reverse.unipotentSubgroup F.Carrier)
        (targetRadical F B.reverse (thetaWeyl σ)) :=
  Homeomorph.Quotient.congr (radicalHomeomorph F c hc hcont B σ) fun x₁ x₂ => by
    rw [QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply, Subgroup.mem_subgroupOf,
      Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      Subgroup.coe_inv]
    change _ ↔ glTwist c n hc x₂ * (glTwist c n hc x₁)⁻¹ ∈ _
    rw [← map_inv, ← map_mul, ← glTwist_map_unipotentSubgroup c hc B, glTwist_mem_map_iff]

/-- The twisted chart: the chart of `(U ∩ U') \ U'` followed by the quotient homeomorphism is
the chart of `(V ∩ V') \ V'` after the twist on the inversion subgroups. -/
private theorem quotientHomeomorph_chart (B : BlockShape n) (σ : Equiv.Perm (Fin B.length))
    (hw : thetaWeyl (B.blockPermutation σ⁻¹) = B.reverse.blockPermutation (thetaWeyl σ)⁻¹) :
    quotientHomeomorph F c hc hcont B σ ∘ Unnormalized.inversionQuotientChart F B σ =
      Unnormalized.inversionQuotientChart F B.reverse (thetaWeyl σ) ∘
        twistInversion F c hc hw := by
  funext m
  simp only [Function.comp_apply, Unnormalized.inversionQuotientChart_apply]
  change Quotient.mk _ (radicalHomeomorph F c hc hcont B σ _) = Quotient.mk _ _
  congr 1
  apply Subtype.ext
  change glTwist c n hc ((weylRepresentative (F := F) B σ)⁻¹ * m.val *
      (weylRepresentative (F := F) B σ)⁻¹⁻¹) =
    (weylRepresentative (F := F) B.reverse (thetaWeyl σ))⁻¹ * glTwist c n hc m.val *
      (weylRepresentative (F := F) B.reverse (thetaWeyl σ))⁻¹⁻¹
  simp only [map_mul, map_inv, glTwist_weylRepresentative]

/-- **AGIKMS Lemma 3.4.1, pinned transport of the inversion measure.** -/
theorem pinnedMeasure : PinnedMeasureStatement.{u, v} := by
  unfold PinnedMeasureStatement
  intro p _ F K _ _ c hc hcont n B σ
  dsimp only
  refine ⟨glTwist_map_targetRadical F c hc B σ, quotientHomeomorph F c hc hcont B σ, ?_, ?_⟩
  · intro x y hxy
    exact congrArg (Quotient.mk _) (Subtype.ext hxy)
  · intro _ _ μ _
    have hw := thetaWeyl_weyl B σ
    let _ : MeasurableSpace (inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) := borel _
    have _ : BorelSpace (inversionUnipotent F.Carrier (B.blockPermutation σ⁻¹)) := ⟨rfl⟩
    let _ : MeasurableSpace (inversionUnipotent F.Carrier
      (B.reverse.blockPermutation (thetaWeyl σ)⁻¹)) := borel _
    have _ : BorelSpace (inversionUnipotent F.Carrier
      (B.reverse.blockPermutation (thetaWeyl σ)⁻¹)) := ⟨rfl⟩
    let _ : MeasurableSpace (QuotientSpace (U := B.unipotentSubgroup F.Carrier)
      (targetRadical F B σ)) := borel _
    have _ : BorelSpace (QuotientSpace (U := B.unipotentSubgroup F.Carrier)
      (targetRadical F B σ)) := ⟨rfl⟩
    let _ : MeasurableSpace (QuotientSpace (U := B.reverse.unipotentSubgroup F.Carrier)
      (targetRadical F B.reverse (thetaWeyl σ))) := borel _
    have _ : BorelSpace (QuotientSpace (U := B.reverse.unipotentSubgroup F.Carrier)
      (targetRadical F B.reverse (thetaWeyl σ))) := ⟨rfl⟩
    -- the statement elaborates `thetaWeyl σ` at `n := B.length`
    let _ : MeasurableSpace (QuotientSpace (U := B.reverse.unipotentSubgroup F.Carrier)
      (targetRadical F B.reverse (thetaWeyl (n := B.length) σ))) := borel _
    have _ : BorelSpace (QuotientSpace (U := B.reverse.unipotentSubgroup F.Carrier)
      (targetRadical F B.reverse (thetaWeyl (n := B.length) σ))) := ⟨rfl⟩
    rw [Unnormalized.inversionMeasure_eq_map F B σ μ]
    refine ⟨(quotientHomeomorph F c hc hcont B σ).continuous.measurable, ?_⟩
    refine Eq.trans ?_ (Unnormalized.inversionMeasure_eq_map F B.reverse (thetaWeyl σ) μ).symm
    -- `rw` cannot abstract here (`B.reverse.length` is `B.length` only up to unfolding)
    refine (Measure.map_map (quotientHomeomorph F c hc hcont B σ).continuous.measurable
      (Unnormalized.inversionQuotientChart F B σ).continuous.measurable).trans ?_
    refine (congrArg (fun f => Measure.map f _)
      (quotientHomeomorph_chart F c hc hcont B σ hw)).trans ?_
    refine (Measure.map_map
      (Unnormalized.inversionQuotientChart F B.reverse (thetaWeyl σ)).continuous.measurable
      (continuous_twistInversion F c hc hcont hw).measurable).symm.trans ?_
    exact congrArg (Measure.map _) (map_twistInversion F c hc hcont μ hw)

end Measures

end Langlands.Endoscopy.TwistedGL
