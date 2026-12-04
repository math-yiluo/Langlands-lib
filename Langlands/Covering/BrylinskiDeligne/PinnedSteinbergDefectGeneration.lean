import Langlands.Covering.BrylinskiDeligne.PinnedSteinbergRootSymbol

/-!
# Generation of the kernel of the pinned Steinberg projection by long simple defects

When the pinned Steinberg projection is a universal central extension, a subgroup of the
Steinberg group that contains the torus defects at every long simple root contains the
torus defects at every root. If moreover the projection factors injectively through the
torus-defect quotient, every subgroup of the kernel with this property is the whole kernel.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix
open scoped CategoryTheory.MonObj commutatorElement

namespace Langlands.Covering.BrylinskiDeligne.PinnedSteinbergDefect

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence
open Langlands.GroupTheory Langlands.KTheory

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G)

local instance : p.rootDatum.IsReduced := p.isReduced
local instance : Module.Finite ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
local instance : Module.Free ℤ (characterLattice p.torus) :=
  (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1

variable {D : ChevalleyLieData p.rootDatum p.base}
  (M : D.toChevalleyData.ChevGroup k) (r : SteinbergRank)

local instance : IsAffineHom M.H.X.hom := M.affine
local instance : IsAffine M.H.X.left := isAffine_of_isAffineHom M.H.X.hom
local instance : Smooth M.H.X.hom := M.smooth

local notation "P" => p.rootDatum
local notation "S" => chevalleySteinbergData D r
local notation "π" => pinnedSteinbergProjection p M r
local notation "X" => SteinbergGroup.rootGenerator (F := k) S
local notation "H" => SteinbergGroup.torusWord (F := k) S
set_option quotPrecheck false in
local notation "ψ" => rationalPoints.map (p.chevalleyIso M).groupIso.hom

/-- All torus defects at the root `α` lie in the subgroup `K`. -/
def DefectsIn (K : Subgroup (SteinbergGroup k (chevalleySteinbergData D r)))
    (α : p.rootIndex) : Prop :=
  ∀ a b : kˣ, SteinbergGroup.torusDefect (chevalleySteinbergData D r) α a b ∈ K

/-- The comparison of root lengths used for long roots: `α` is long when
`|⟨β, α^∨⟩| ≤ |⟨α, β^∨⟩|` for every root `β`. -/
def IsLongRoot (α : p.rootIndex) : Prop :=
  ∀ β : p.rootIndex, (p.rootDatum.pairing β α).natAbs ≤ (p.rootDatum.pairing α β).natAbs

private theorem pairingIn_eq_pairing' (i j : p.rootIndex) :
    p.rootDatum.pairingIn ℤ i j = p.rootDatum.pairing i j := by
  simpa only [Algebra.algebraMap_self_apply] using p.rootDatum.algebraMap_pairingIn ℤ i j

private theorem pairing_mul_root_length' (B : p.rootDatum.RootPositiveForm ℤ)
    (i j : p.rootIndex) :
    p.rootDatum.pairing j i * B.rootLength i = p.rootDatum.pairing i j * B.rootLength j := by
  simpa only [pairingIn_eq_pairing' p] using B.pairingIn_mul_eq_pairingIn_mul_swap i j

variable (h : IsUniversalCentralExtension.{u} (pinnedSteinbergProjection p M r))

include h in
/-- A lift of a conjugation of rank-one pairs carries defect membership back. -/
theorem defectsIn_of_conjugation (K : Subgroup (SteinbergGroup k S)) (α β : p.rootIndex)
    (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (g : SteinbergGroup k S) (c : kˣ)
    (ht : ∀ a, π (g * H α a * g⁻¹) = π (H β a))
    (hx : ∀ z, π (g * X α z * g⁻¹) = π (X β ((c : k) * z)))
    (hy : ∀ z, π (g * X ((S).opposite α) z * g⁻¹) = π (X ((S).opposite β) ((↑c⁻¹ : k) * z)))
    (hβ : DefectsIn p r K β) : DefectsIn p r K α := by
  intro a b
  have he := congrArg Subtype.val
    (defect_eq_of_conjugation p M r h α β v hv g c ht hx hy a b)
  have he' : SteinbergGroup.torusDefect S α a b =
      (SteinbergGroup.torusDefect S β a c)⁻¹ * (SteinbergGroup.torusDefect S β b c)⁻¹ *
        SteinbergGroup.torusDefect S β a b * SteinbergGroup.torusDefect S β (a * b) c := he
  rw [he']
  exact K.mul_mem (K.mul_mem (K.mul_mem (K.inv_mem (hβ a c)) (K.inv_mem (hβ b c))) (hβ a b))
    (hβ (a * b) c)

include h in
/-- A conjugation of rank-one pairs in the model carries defect membership back. -/
theorem defectsIn_of_model_conjugation (K : Subgroup (SteinbergGroup k S)) (α β : p.rootIndex)
    (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (n : rationalPoints M.H) (c : kˣ)
    (ht : ∀ a, MulAut.conj n (M.corootPt α a) = M.corootPt β a)
    (hx : ∀ z, MulAut.conj n (M.steinbergX α z) = M.steinbergX β ((c : k) * z))
    (hy : ∀ z, MulAut.conj n (M.steinbergX ((S).opposite α) z) =
      M.steinbergX ((S).opposite β) ((↑c⁻¹ : k) * z))
    (hβ : DefectsIn p r K β) : DefectsIn p r K α := by
  obtain ⟨g, hg⟩ := h.isCentralExtension.1 (ψ n)
  refine defectsIn_of_conjugation p M r h K α β v hv g c ?_ ?_ ?_ hβ
  · intro a
    simpa only [MulAut.conj_apply, map_mul, map_inv, hg, model_projection_torusWord] using
      congrArg ψ (ht a)
  · intro z
    simpa only [MulAut.conj_apply, map_mul, map_inv, hg, model_projection_rootGenerator] using
      congrArg ψ (hx z)
  · intro z
    simpa only [MulAut.conj_apply, map_mul, map_inv, hg, model_projection_rootGenerator] using
      congrArg ψ (hy z)

private theorem sl2Weyl_mul_upper' (t : k) :
    sl2Weyl * sl2Upper t = sl2Lower (-t) * sl2Weyl := by
  apply Subtype.ext
  change !![(0 : k), 1; -1, 0] * !![1, t; 0, 1] = !![1, 0; -t, 1] * !![0, 1; -1, 0]
  simp

private theorem sl2Weyl_mul_lower' (t : k) :
    sl2Weyl * sl2Lower t = sl2Upper (-t) * sl2Weyl := by
  apply Subtype.ext
  change !![(0 : k), 1; -1, 0] * !![1, 0; t, 1] = !![1, -t; 0, 1] * !![0, 1; -1, 0]
  simp

include h in
/-- Defect membership passes from a root to its opposite. -/
theorem defectsIn_opposite (K : Subgroup (SteinbergGroup k S)) (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    (α : p.rootIndex) (hα : DefectsIn p r K α) : DefectsIn p r K ((S).opposite α) := by
  let R := M.rootRankOne α
  let n := R sl2Weyl
  refine defectsIn_of_model_conjugation p M r h K ((S).opposite α) α v hv n (-1) ?_ ?_ ?_ hα
  · intro a
    simp only [chevalleySteinbergData_opposite, negIndex_apply, M.corootPt_opposite]
    rw [← M.rootRankOne_diag, ← M.rootRankOne_diag]
    change MulAut.conj n (R (sl2Diag a⁻¹)) = R (sl2Diag a)
    rw [MulAut.conj_apply, ← map_mul, Langlands.GroupScheme.SplitExistence.sl2Weyl_mul_diag, inv_inv, map_mul,
      mul_inv_cancel_right]
  · intro z
    simp only [chevalleySteinbergData_opposite, Units.val_neg, Units.val_one, neg_one_mul]
    rw [← M.rootRankOne_lower, ← M.rootRankOne_upper]
    change MulAut.conj n (R (sl2Lower z)) = R (sl2Upper (-z))
    rw [MulAut.conj_apply, ← map_mul, sl2Weyl_mul_lower', map_mul, mul_inv_cancel_right]
  · intro z
    simp only [chevalleySteinbergData_opposite, negIndex_negIndex, inv_neg, inv_one,
      Units.val_neg, Units.val_one, neg_one_mul]
    rw [← M.rootRankOne_upper, ← M.rootRankOne_lower]
    change MulAut.conj n (R (sl2Upper z)) = R (sl2Lower (-z))
    rw [MulAut.conj_apply, ← map_mul, sl2Weyl_mul_upper', map_mul, mul_inv_cancel_right]

include h in
/-- A positive root is conjugate to a simple root carrying the same comparison of lengths,
and defect membership passes from that simple root to the given root. -/
theorem exists_simple_defectsIn_of_isPos (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (α : p.rootIndex)
    (hpos : p.base.IsPos α) :
    ∃ i : p.base.support, (IsLongRoot p α → IsLongRoot p i) ∧
      ∀ K : Subgroup (SteinbergGroup k S), DefectsIn p r K i → DefectsIn p r K α := by
  obtain ⟨i, w, n, _, hw, _, _, hn⟩ := M.exists_rootRankOne_eq_conj_simple α hpos
  have hpair (i j : p.rootIndex) :
      p.rootDatum.pairing (p.rootDatum.weylGroupToPerm w i)
        (p.rootDatum.weylGroupToPerm w j) = p.rootDatum.pairing i j :=
    w.val.toHom.pairing
  have hRankOne (x : Matrix.SpecialLinearGroup (Fin 2) k) :
      MulAut.conj n⁻¹ (M.rootRankOne α x) = M.rootRankOne i x := by
    rw [hn, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← MulAut.mul_apply, ← map_mul,
      inv_mul_cancel, map_one, MulAut.one_apply]
  refine ⟨i, fun hlong j => ?_, fun K hi => ?_⟩
  · simpa only [← hw, hpair] using hlong (p.rootDatum.weylGroupToPerm w j)
  · refine defectsIn_of_model_conjugation p M r h K α i v hv n⁻¹ 1 ?_ ?_ ?_ hi
    · intro a
      simpa only [M.rootRankOne_diag] using hRankOne (sl2Diag a)
    · intro z
      simpa only [M.rootRankOne_upper, Units.val_one, one_mul] using hRankOne (sl2Upper z)
    · intro z
      simpa only [M.rootRankOne_lower, chevalleySteinbergData_opposite, inv_one,
        Units.val_one, one_mul] using hRankOne (sl2Lower z)

include h in
/-- If `⟨α, β^∨⟩ = ±1`, the defects at `α` are commutators of torus words of `α` and `β`, so
defect membership passes from `β` to `α`. -/
theorem defectsIn_of_unit_pairing (K : Subgroup (SteinbergGroup k S)) {α β : p.rootIndex}
    (hpair : p.rootDatum.pairing α β = 1 ∨ p.rootDatum.pairing α β = -1)
    (hβ : DefectsIn p r K β) : DefectsIn p r K α := by
  have key (a c : kˣ) :
      SteinbergGroup.torusDefect S α a (c ^ p.rootDatum.pairing α β) ∈ K := by
    have h1 := commutator_torusWord_torusWord p M r h β α c a
    have h2 := commutator_torusWord_torusWord p M r h α β a c
    have he : SteinbergGroup.torusDefect S α a (c ^ p.rootDatum.pairing α β) =
        (SteinbergGroup.torusDefect S β c (a ^ p.rootDatum.pairing β α))⁻¹ := by
      rw [← inv_inv (SteinbergGroup.torusDefect S α a (c ^ p.rootDatum.pairing α β)), ← h1,
        commutatorElement_inv, h2]
    rw [he]
    exact K.inv_mem (hβ c _)
  intro a b
  rcases hpair with e | e
  · simpa only [e, zpow_one] using key a b
  · simpa only [e, _root_.zpow_neg, zpow_one, inv_inv] using key a b⁻¹

include h in
/-- Defect membership at the long roots gives defect membership at every root, by descending
induction on the root length through roots with unit pairing. -/
theorem defectsIn_of_long (K : Subgroup (SteinbergGroup k S))
    (hlong : ∀ α : p.rootIndex, IsLongRoot p α → DefectsIn p r K α) :
    ∀ α : p.rootIndex, DefectsIn p r K α := by
  classical
  let : Fintype p.rootIndex := Fintype.ofFinite _
  let form := p.rootDatum.posRootForm ℤ
  let bad := Finset.univ.filter fun α => ¬ DefectsIn p r K α
  intro β
  by_contra hβ
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image bad form.rootLength
    ⟨β, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hβ⟩⟩
  have hbad : ¬ DefectsIn p r K i := (Finset.mem_filter.mp hi).2
  have hnotLong : ¬ IsLongRoot p i := fun hiLong => hbad (hlong i hiLong)
  simp only [IsLongRoot, not_forall, not_le] at hnotLong
  obtain ⟨j, hlt⟩ := hnotLong
  have hlen := pairing_mul_root_length' p form j i
  have hcases := p.rootDatum.pairingIn_pairingIn_mem_set_of_isCrystal_of_isRed i j
  simp only [pairingIn_eq_pairing' p, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.mk.injEq] at hcases
  have ⟨hunit, hlength⟩ :
      (p.rootDatum.pairing i j = 1 ∨ p.rootDatum.pairing i j = -1) ∧
        form.rootLength i < form.rootLength j := by
    have hpos := form.rootLength_pos i
    rcases hcases with e | e | e | e | e | e | e | e | e | e | e | e | e
    all_goals (rw [e.1, e.2] at hlt hlen; rw [e.1])
    all_goals norm_num at hlt
    all_goals norm_num at hlen ⊢
    all_goals omega
  have hj : DefectsIn p r K j := by
    by_contra hbadj
    exact (not_le_of_gt hlength) (hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbadj⟩))
  exact hbad (defectsIn_of_unit_pairing p M r h K hunit hj)

include h in
/-- Defect membership at the long simple roots gives defect membership at every root. -/
theorem defectsIn_of_long_simple (K : Subgroup (SteinbergGroup k S)) (v : kˣ)
    (hv : (v : k) ^ 2 ≠ 1)
    (hsimple : ∀ i : p.base.support, IsLongRoot p i → DefectsIn p r K i) :
    ∀ α : p.rootIndex, DefectsIn p r K α := by
  have hpos (α : p.rootIndex) (hα : p.base.IsPos α) (hl : IsLongRoot p α) :
      DefectsIn p r K α := by
    obtain ⟨i, hi, hK⟩ := exists_simple_defectsIn_of_isPos p M r h v hv α hα
    exact hK K (hsimple i (hi hl))
  apply defectsIn_of_long p M r h K
  intro α hα
  by_cases hp : p.base.IsPos α
  · exact hpos α hp hα
  · let β := (S).opposite α
    have hβ : p.base.IsPos β :=
      (RootPairing.Base.IsPos.neg_iff_not p.base α).mpr hp
    have hl : IsLongRoot p β := fun j => by
      change (p.rootDatum.pairing j (p.rootDatum.reflectionPerm α α)).natAbs ≤
        (p.rootDatum.pairing (p.rootDatum.reflectionPerm α α) j).natAbs
      simpa only [p.rootDatum.pairing_reflectionPerm_self_right,
        p.rootDatum.pairing_reflectionPerm_self_left, Int.natAbs_neg] using hα j
    simpa only [β, (S).opposite_involutive α] using
      defectsIn_opposite p M r h K v hv β (hpos β hβ hl)

include h in
/-- A root of maximal length is long, and it is conjugate to a simple root, so some simple
root is long. -/
theorem exists_isLongRoot_simple (v : kˣ) (hv : (v : k) ^ 2 ≠ 1) (i₀ : p.base.support) :
    ∃ i : p.base.support, IsLongRoot p i := by
  classical
  let : Fintype p.rootIndex := Fintype.ofFinite _
  let form := p.rootDatum.posRootForm ℤ
  obtain ⟨a, -, ha⟩ := Finset.exists_max_image (Finset.univ : Finset p.rootIndex)
    form.rootLength ⟨(i₀ : p.rootIndex), Finset.mem_univ _⟩
  have hlong : IsLongRoot p a := fun β => by
    have h1 := congrArg Int.natAbs (pairing_mul_root_length' p form a β)
    simp only [Int.natAbs_mul] at h1
    have hla : 0 < (form.rootLength a).natAbs :=
      Int.natAbs_pos.mpr (form.rootLength_pos a).ne'
    have hlb : (form.rootLength β).natAbs ≤ (form.rootLength a).natAbs := by
      have hb := ha β (Finset.mem_univ _)
      have hpa := form.rootLength_pos a
      have hpb := form.rootLength_pos β
      omega
    refine Nat.le_of_mul_le_mul_right ?_ hla
    rw [h1]
    exact Nat.mul_le_mul_left _ hlb
  by_cases hp : p.base.IsPos a
  · obtain ⟨i, hi, -⟩ := exists_simple_defectsIn_of_isPos p M r h v hv a hp
    exact ⟨i, hi hlong⟩
  · let β := (S).opposite a
    have hβ : p.base.IsPos β :=
      (RootPairing.Base.IsPos.neg_iff_not p.base a).mpr hp
    have hl : IsLongRoot p β := fun j => by
      change (p.rootDatum.pairing j (p.rootDatum.reflectionPerm a a)).natAbs ≤
        (p.rootDatum.pairing (p.rootDatum.reflectionPerm a a) j).natAbs
      simpa only [p.rootDatum.pairing_reflectionPerm_self_right,
        p.rootDatum.pairing_reflectionPerm_self_left, Int.natAbs_neg] using hlong j
    obtain ⟨i, hi, -⟩ := exists_simple_defectsIn_of_isPos p M r h v hv β hβ
    exact ⟨i, hi hl⟩

include h in
/-- If the projection factors injectively through the torus-defect quotient, a subgroup of the
kernel containing the defects at the long simple roots is the whole kernel. -/
theorem ker_le_of_long_simple (hP : Function.Injective (pinnedTorusDefectProjection p M r))
    (K : Subgroup (SteinbergGroup k S)) (hK : K ≤ (π).ker) (v : kˣ) (hv : (v : k) ^ 2 ≠ 1)
    (hsimple : ∀ i : p.base.support, IsLongRoot p i → DefectsIn p r K i) :
    (π).ker ≤ K := by
  have : K.Normal := Subgroup.normal_of_le_center (hK.trans h.isCentralExtension.2)
  rw [← pinnedTorusDefectProjection_comp, MonoidHom.ker_comp_of_injective _ _ hP,
    SteinbergGroup.ker_toTorusDefectQuotient]
  apply Subgroup.normalClosure_le_normal
  simp only [Set.iUnion_subset_iff, Set.singleton_subset_iff, SetLike.mem_coe]
  intro β a b
  exact defectsIn_of_long_simple p M r h K v hv hsimple β a b

end Langlands.Covering.BrylinskiDeligne.PinnedSteinbergDefect
