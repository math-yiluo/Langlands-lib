import Langlands.Endoscopy.LieKernel.NonstandardChangeRoots
import Langlands.Endoscopy.Weighted.LocalExponential.TorusValues

/-! # The roots of a regular chart are the roots of the pinned torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.LieKernel.NonstandardChangeCharts

open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Nonstandard
open Langlands.Endoscopy.TransferFactor Langlands.Endoscopy.LocalDuality
open NonstandardChangeWeights NonstandardChangeRoots

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

section Abelian

variable {k : Type} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)

/-- The tangents of a commutative group have weight zero. -/
theorem targetMap_mem_weightSpace_zero (v : lieKernel T.toGrp k) :
    Additive.ofMul (Lie.targetMap i k v) ∈ weightSpace i 0 := by
  intro A _ _ t
  rw [Lie.characterValue_zero, Units.val_one, one_smul]
  have hn := lieKernelMap_target i (Algebra.ofId k A) v
  change Additive.ofMul (lieKernelConjugation G (t ≫ i.hom.hom)
    (lieKernelMap G (Algebra.ofId k A) (Lie.targetMap i k v))) =
    Additive.ofMul (lieKernelMap G (Algebra.ofId k A) (Lie.targetMap i k v))
  rw [hn, ← Lie.targetMap_conjugation]
  congr 2
  apply Subtype.ext
  rw [lieKernelConjugation_val, mul_comm (Lie.constant T.toGrp t), mul_inv_cancel_right]

/-- The tangents of a commutative group commute. -/
theorem targetMap_lie_targetMap (v w : lieKernel T.toGrp k) :
    ⁅Additive.ofMul (Lie.targetMap i k v), Additive.ofMul (Lie.targetMap i k w)⁆ = 0 := by
  rw [bracket_of_mem_weightSpace i v (targetMap_mem_weightSpace_zero i w),
    Lie.characterValue_zero, Units.val_one]
  exact zero_smul _ _

end Abelian

section Reduced

variable {J M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module.IsTorsionFree ℤ M]

/-- In a reduced integral root pairing, two roots with positively proportional multiples
are equal. -/
theorem root_eq_of_zsmul (P : RootPairing J ℤ M N) [P.IsReduced] {a c : J} {m n : ℤ}
    (hm : 0 < m) (hn : 0 < n) (h : m • P.root a = n • P.root c) : a = c := by
  have hdep : ¬ LinearIndependent ℤ ![P.root a, P.root c] := by
    rw [LinearIndependent.pair_iff]
    intro hli
    have := hli m (-n) (by rw [neg_smul, ← sub_eq_add_neg, h, sub_self])
    exact hm.ne' this.1
  rcases RootPairing.IsReduced.eq_or_eq_neg a c hdep with h1 | h1
  · exact P.root.injective h1
  · exfalso
    rw [h1, smul_neg] at h
    have h2 : (m + n) • P.root c = 0 := by rw [add_smul, ← h, add_neg_cancel]
    rcases smul_eq_zero.mp h2 with h3 | h3
    · omega
    · exact P.ne_zero c h3

end Reduced

section Chart

variable {F K : Type} [Field F] [Field K] [Algebra F K] {D : DiagramPinned F K} {z : D.lie}

/-- Chart values are equivariant for the Galois action on geometric characters. -/
theorem chartValue_galois {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (σ : K ≃ₐ[F] K) (v : lieKernel T.toGrp F) (α : splitCharacters F K T) :
    chartValue K v (characterLattice.galoisRepresentation F K T σ α) = σ (chartValue K v α) :=
  LocalExp.tangentValue_galois F K T v σ α

/-- Chart values are additive in the character. -/
theorem chartValue_neg {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (v : lieKernel T.toGrp F) (α : splitCharacters F K T) :
    chartValue K v (-α) = -chartValue K v α :=
  map_neg (LocalExp.tangentValue (LocalExp.tangentExtension F K T v)) α

local notation "b" => algebraBaseMap F K

theorem chartValue_zero {T : CommGroupScheme (Spec (CommRingCat.of F))}
    (v : lieKernel T.toGrp F) : chartValue K v (0 : splitCharacters F K T) = 0 := by
  unfold chartValue
  rw [Lie.characterValue_zero, Units.val_one]
  rfl

theorem chart_point_eq (C : LieTrace.RegularChart (G := D.group) z) :
    Additive.ofMul (Lie.targetMap C.i F C.t) = z := by
  rw [C.point]
  rfl

/-- The rational tangents of a regular chart centralize its point. -/
theorem chart_mem_centralizer (C : LieTrace.RegularChart (G := D.group) z)
    (v : lieKernel C.T.toGrp F) :
    Additive.ofMul (Lie.targetMap C.i F v) ∈ centralizerLie D z := by
  apply LinearMap.mem_ker.mpr
  rw [LieModule.toEnd_apply_apply]
  have h := targetMap_lie_targetMap C.i C.t v
  rwa [chart_point_eq C] at h

/-- Every rational centralizer direction of the point of a regular chart is a chart tangent. -/
theorem chart_surjective (C : LieTrace.RegularChart (G := D.group) z) {V : D.lie}
    (hV : V ∈ centralizerLie D z) : ∃ v, Additive.ofMul (Lie.targetMap C.i F v) = V := by
  have : IsAffineHom C.T.X.hom := IsClosedSubgroup.isAffineHom_source C.maximal.2.1
  have hl := LinearMap.mem_ker.mp hV
  rw [LieModule.toEnd_apply_apply] at hl
  have hmem := Lie.mem_elementCentralizerLie_of_lie_eq_zero D.group z V hl
  have hrange := SubgroupFunctor.lie_eq_range _ F C.i C.represents
  have hmem' : V ∈ LinearMap.range (Lie.targetMapLinear C.i F) := by
    rw [← hrange]
    exact hmem
  obtain ⟨v, hv⟩ := hmem'
  exact ⟨v.toMul, hv⟩

set_option maxHeartbeats 1000000 in
/-- For a regular chart whose point is conjugated to a regular toral point, the roots of the
chart torus correspond bijectively to the roots of the pinned torus, compatibly with the
chart values and the pinned coordinates of all rational tangents. -/
theorem exists_root_equiv [CharZero K] (hG : IsConnectedReductive D.group)
    (C : LieTrace.RegularChart (G := D.group) z)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange b).obj C.T).toGrp)
    (g : Lie.AffinePoints D.group K) (U : lieKernel C.T.toGrp F → ToralPoint D.datum K)
    (hU : ∀ v, AtTorus D g (Additive.ofMul (Lie.targetMap C.i F v)) (U v))
    {X : ToralPoint D.datum K} (hX : ToralRegular X) (hz : AtTorus D g z X) :
    ∃ Φ : {α // α ∈ rootFinset K C.i} ≃ D.datum.I,
      ∀ α v, chartValue K v α.val = U v (D.datum.datum.root (Φ α)) := by
  have : IsAffineHom C.T.X.hom := IsClosedSubgroup.isAffineHom_source C.maximal.2.1
  have : IsClosedImmersion C.i.hom.hom.left := C.maximal.2.1
  have : LocallyOfFiniteType C.T.X.hom := by
    rw [← Over.w C.i.hom.hom]
    infer_instance
  have hfin := roots_baseChange_finite hG C.i hT
  have hUt : U C.t = X := by
    have h := hU C.t
    rw [chart_point_eq C] at h
    exact IdentifiedCentralizersProof.atTorus_unique h hz
  -- chart roots to pinned roots
  have hι : ∀ α : {α // α ∈ rootFinset K C.i}, ∃ j : D.datum.I,
      ∀ v, chartValue K v α.val = U v (D.datum.datum.root j) := by
    intro α
    have hα : α.val ∈ rootSet K C.i := (mem_rootFinset hfin).mp α.property
    obtain ⟨χ, hχW, hχ⟩ := chart_to_pinned C.i g U hU hα
    have hχ0 : χ ≠ 0 := by
      rintro rfl
      apply hα.1
      exact chartValue_ext hT fun v => by rw [← hχ v, chartValue_zero, map_zero]
    have hroot : χ ∈ roots D.pin.toSplitPinning.inclusion := ⟨hχ0, hχW⟩
    rw [← D.pin.toSplitPinning.isRootDatum.2.1] at hroot
    obtain ⟨j, hj⟩ := hroot
    exact ⟨j, fun v => (hχ v).symm.trans (congrArg (U v) hj.symm)⟩
  -- pinned roots to chart roots
  have hκ : ∀ j : D.datum.I, ∃ α : {α // α ∈ rootFinset K C.i},
      ∀ v, chartValue K v α.val = U v (D.datum.datum.root j) := by
    intro j
    have hroot : D.pin.toSplitPinning.rootDatum.root j ∈
        roots D.pin.toSplitPinning.inclusion := by
      rw [← D.pin.toSplitPinning.isRootDatum.2.1]
      exact ⟨j, rfl⟩
    obtain ⟨α, hαW, hα⟩ := pinned_to_chart C.i hT g U hU hroot.2
    have hα0 : α ≠ 0 := by
      rintro rfl
      apply hX j
      rw [← hUt]
      exact (hα C.t).symm.trans (chartValue_zero C.t)
    exact ⟨⟨α, (mem_rootFinset hfin).mpr ⟨hα0, hαW⟩⟩, hα⟩
  choose ix hιs using hι
  choose κ hκs using hκ
  refine ⟨{ toFun := ix, invFun := κ, left_inv := ?_, right_inv := ?_ }, hιs⟩
  · intro α
    apply Subtype.ext
    exact chartValue_ext hT fun v => by rw [hκs, hιs]
  · intro j
    apply D.datum.datum.root.injective
    exact pinned_ext C g U hU hz fun v => by rw [← hιs, hκs]

/-- Two roots of a regular chart whose chart values are positively proportional at every
rational tangent are equal. -/
theorem eq_of_pos_smul_chartValue [CharZero K] (hG : IsConnectedReductive D.group)
    (C : LieTrace.RegularChart (G := D.group) z)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange b).obj C.T).toGrp)
    (g : Lie.AffinePoints D.group K) (U : lieKernel C.T.toGrp F → ToralPoint D.datum K)
    (hU : ∀ v, AtTorus D g (Additive.ofMul (Lie.targetMap C.i F v)) (U v))
    {X : ToralPoint D.datum K} (hX : ToralRegular X) (hz : AtTorus D g z X)
    {α₁ α₂ : {α // α ∈ rootFinset K C.i}} {q₁ q₂ : ℚ} (hq₁ : 0 < q₁) (hq₂ : 0 < q₂)
    (h : ∀ v, (q₁ : K) * chartValue K v α₁.val = (q₂ : K) * chartValue K v α₂.val) :
    α₁ = α₂ := by
  obtain ⟨Φ, hΦ⟩ := exists_root_equiv hG C hT g U hU hX hz
  apply Φ.injective
  have : Module.Free ℤ D.datum.X := (TorusSurjectionIsogenySection.characterLattice_free_finite
    D.pin.toSplitPinning.isSplitTorus).1
  have : D.datum.datum.IsReduced := D.datum.reduced
  have hm : (0 : ℤ) < q₁.num * q₂.den :=
    mul_pos (Rat.num_pos.mpr hq₁) (by exact_mod_cast q₂.den_pos)
  have hn : (0 : ℤ) < q₂.num * q₁.den :=
    mul_pos (Rat.num_pos.mpr hq₂) (by exact_mod_cast q₁.den_pos)
  apply root_eq_of_zsmul D.datum.datum hm hn
  apply pinned_ext C g U hU hz
  intro v
  rw [map_zsmul, map_zsmul, zsmul_eq_mul, zsmul_eq_mul, ← hΦ, ← hΦ]
  have hd₁ : (q₁.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q₁.den_nz
  have hd₂ : (q₂.den : K) ≠ 0 := Nat.cast_ne_zero.mpr q₂.den_nz
  have h1 := h v
  rw [Rat.cast_def q₁, Rat.cast_def q₂] at h1
  field_simp at h1
  push_cast
  linear_combination h1

end Chart

end Langlands.Endoscopy.LieKernel.NonstandardChangeCharts
