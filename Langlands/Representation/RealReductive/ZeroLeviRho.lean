import Langlands.Representation.RealReductive.ChamberPointRootKernel
import Langlands.Representation.RealReductive.NilradicalDeterminant
import Langlands.Representation.RealReductive.ZeroLeviMinimalPair

/-! # The half-sum of roots on the complementary split component -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup Module

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

private theorem mem_iSup_rootSpace_eigenvalue {H : P₀.splitPart} {r : ℝ} {Y : 𝔸}
    (hY : Y ∈ R.lieAlgebra) (hEig : adOp (H : 𝔸) Y = r • Y) :
    Y ∈ ⨆ α : Module.Dual ℝ P₀.splitPart, ⨆ (_ : α H = r), P₀.rootSpace α := by
  let A := ⨆ α : Module.Dual ℝ P₀.splitPart, ⨆ (_ : α H = r), P₀.rootSpace α
  let B := ⨆ α : Module.Dual ℝ P₀.splitPart, ⨆ (_ : α H ≠ r), P₀.rootSpace α
  let E := (adOp (H : 𝔸)).eigenspace
  have hr (α : Module.Dual ℝ P₀.splitPart) : P₀.rootSpace α ≤ E (α H) :=
    fun Z hZ => Module.End.mem_eigenspace_iff.mpr ((P₀.mem_rootSpace.mp hZ).2 H)
  have hA : A ≤ E r := iSup₂_le fun α hα => hα ▸ hr α
  have hB : B ≤ ⨆ s : ℝ, ⨆ (_ : s ≠ r), E s :=
    iSup₂_le fun α hα => (hr α).trans (le_iSup₂_of_le (α H) hα le_rfl)
  have hAB : Y ∈ A ⊔ B := by
    rw [← iSup_split (fun α => P₀.rootSpace α) (fun α => α H = r),
      P₀.iSup_rootSpace_eq_lieAlgebra]
    exact hY
  obtain ⟨X, hX, Z, hZ, rfl⟩ := Submodule.mem_sup.mp hAB
  have hsum : X + Z ∈ E r := Module.End.mem_eigenspace_iff.mpr hEig
  have hz : Z ∈ E r := by simpa using (E r).sub_mem hsum (hA hX)
  have hdisjoint := iSupIndep_def.mp (Module.End.eigenspaces_iSupIndep (adOp (H : 𝔸))) r
  have hz₀ := Submodule.disjoint_def.mp hdisjoint Z hz (hB hZ)
  simpa only [hz₀, add_zero] using hX

/-- The expanding nilradical is the sum of the minimal root spaces whose roots
are strictly positive at the chamber point. -/
theorem chamberPointParabolic_nilradical_eq (hmin : P₀.IsMinimal) {H : P₀.splitPart}
    (hH : ∀ α ∈ P₀.positiveRoots, 0 ≤ α H) :
    (P₀.chamberPointParabolic hmin H).nilradical =
      ⨆ α : Module.Dual ℝ P₀.splitPart,
        ⨆ (_ : α ∈ P₀.positiveRoots ∧ 0 < α H), P₀.rootSpace α := by
  let P := P₀.chamberPointParabolic hmin H
  let ι := Submodule.inclusion (P₀.chamberPointParabolic_splitPart_le hmin H)
  let V := ⨆ α : Module.Dual ℝ P₀.splitPart,
    ⨆ (_ : α ∈ P₀.positiveRoots ∧ 0 < α H), P₀.rootSpace α
  change P.nilradical = V
  apply le_antisymm
  · refine iSup₂_le fun β hβ Y hY => ?_
    obtain ⟨hYg, hev⟩ := P.mem_rootSpace.mp hY
    have hpos : 0 < β P.regularElement := hβ.2
    refine (show (⨆ α : Module.Dual ℝ P₀.splitPart,
        ⨆ (_ : α H = β P.regularElement), P₀.rootSpace α) ≤ V from ?_)
      (P₀.mem_iSup_rootSpace_eigenvalue (H := H) hYg (hev P.regularElement))
    refine iSup₂_le fun α hα => ?_
    have hαH : 0 < α H := hα ▸ hpos
    by_cases hbot : P₀.rootSpace α = ⊥
    · rw [hbot]
      exact bot_le
    have hroot : P₀.IsRoot α := ⟨fun hz => by simp [hz] at hαH, hbot⟩
    have hαpos : 0 < α P₀.regularElement := by
      rcases lt_or_gt_of_ne (P₀.isRoot_apply_regularElement_ne_zero hroot) with hneg | hp
      · have hn : -α ∈ P₀.positiveRoots := ⟨P₀.isRoot_neg hroot, by simpa using hneg⟩
        have := hH (-α) hn
        simp only [LinearMap.neg_apply] at this
        linarith
      · exact hp
    exact le_iSup₂_of_le α ⟨⟨hroot, hαpos⟩, hαH⟩ le_rfl
  · refine iSup₂_le fun α hα => ?_
    rcases restrict_positiveRoot_chamberPoint hmin hH hα.1 with hzero | hpos
    · exact (hα.2.ne' hzero.1).elim
    · apply (show P₀.rootSpace α ≤ P.rootSpace (α.comp ι) from fun Y hY =>
        P.mem_rootSpace.mpr ⟨(P₀.mem_rootSpace.mp hY).1,
          fun X => (P₀.mem_rootSpace.mp hY).2 (ι X)⟩).trans
      exact le_iSup₂_of_le (α.comp ι) hpos.2 le_rfl

private theorem sum_nonvanishingRoot_eq_zero (hmin : P₀.IsMinimal) {H : P₀.splitPart}
    (hH : ∀ α ∈ P₀.positiveRoots, 0 ≤ α H) (T : P₀.splitPart)
    (hT : (P₀.chamberPointParabolic hmin H).splitProj (T : 𝔸) = 0) :
    (∑ α ∈ P₀.positiveRoots_finite.toFinset with 0 < α H,
      (finrank ℝ (P₀.rootSpace α) : ℝ) * α T) = 0 := by
  classical
  let P := P₀.chamberPointParabolic hmin H
  let hle := P₀.chamberPointParabolic_splitPart_le hmin H
  let Q := P₀.zeroLeviMinimalPair P hmin hle
  let π := P₀.zeroLeviSplitProjection P hmin hle
  let z : P.zeroLeviSubgroup := Q.splitPartExp (π T)
  have hz : (P₀.splitPartExp T : G) = (z : G) := by
    apply R.toUnits_injective
    change R.toUnits (P₀.splitPartExp T : G) = P.zeroLevi.toUnits (z : P.zeroLeviSubgroup)
    rw [P₀.coe_splitPartExp, R.toUnits_exp]
    change _ = P.zeroLevi.toUnits (Q.splitPartExp (π T) : P.zeroLeviSubgroup)
    rw [Q.coe_splitPartExp, P.zeroLevi.toUnits_exp]
    congr 1
    change (T : 𝔸) = (T : 𝔸) - P.splitProj T
    rw [hT, sub_zero]
  have hm : (P₀.splitPartExp T : G) ∈ P.zeroLeviSubgroup := hz ▸ z.property
  let g : P.inducingSubgroup := ⟨(P₀.splitPartExp T : G), P.leviSubgroup_le_inducingSubgroup hm.1⟩
  let S : Set (Module.Dual ℝ P₀.splitPart) := {α | α ∈ P₀.positiveRoots ∧ 0 < α H}
  let V := ⨆ α ∈ S, P₀.rootSpace α
  have hV : V = P.nilradical := (P₀.chamberPointParabolic_nilradical_eq hmin hH).symm
  let _ : Fintype S := (P₀.positiveRoots_finite.subset fun _ h => h.1).fintype
  have hi : iSupIndep fun α : S => P₀.rootSpace α := P₀.iSupIndep_rootSpace.comp Subtype.val_injective
  have hd := DirectSum.isInternal_biSup_submodule_of_iSupIndep (A := P₀.rootSpace) S hi
  let c (α : S) := Module.finBasis ℝ ((P₀.rootSpace α).comap V.subtype)
  let b := (hd.collectedBasis c).map (LinearEquiv.ofEq _ _ hV)
  have hact (i : Σ α : S, Fin (finrank ℝ ((P₀.rootSpace α).comap V.subtype))) :
      P.nilradicalAd g (b i) = Real.exp ((i.1 : Module.Dual ℝ P₀.splitPart) T) • b i := by
    have hmem : ((b i : P.nilradical) : 𝔸) ∈ P₀.rootSpace i.1 := by
      change ((hd.collectedBasis c i : V) : 𝔸) ∈ P₀.rootSpace i.1
      exact hd.collectedBasis_mem c i
    apply Subtype.ext
    rw [coe_nilradicalAd_apply, Submodule.coe_smul]
    exact P₀.ad_splitPartExp_of_mem_rootSpace T hmem
  have hdet : P.nilradicalDet g = Real.exp
      (∑ α ∈ P₀.positiveRoots_finite.toFinset with 0 < α H,
        (finrank ℝ (P₀.rootSpace α) : ℝ) * α T) := by
    rw [P.nilradicalDet_apply, ← LinearMap.det_toMatrix b]
    have hdiag : LinearMap.toMatrix b b (P.nilradicalAd g) =
        Matrix.diagonal fun i => Real.exp ((i.1 : Module.Dual ℝ P₀.splitPart) T) := by
      ext i j
      rw [LinearMap.toMatrix_apply, hact, map_smul, b.repr_self, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst j
        simp
      · simp [hij]
    rw [hdiag, Matrix.det_diagonal, Fintype.prod_sigma]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hdim (α : S) : finrank ℝ ((P₀.rootSpace α).comap V.subtype) = finrank ℝ (P₀.rootSpace α) :=
      (Submodule.comapSubtypeEquivOfLe (le_biSup P₀.rootSpace α.2)).finrank_eq
    simp only [hdim, ← Real.exp_nat_mul, ← Real.exp_sum]
    congr 1
    exact (Finset.sum_subtype _ (fun α => by simp [S])
      (fun α => (finrank ℝ (P₀.rootSpace α) : ℝ) * α T)).symm
  have hdet₂ := P.nilradicalDet_sq_eq_one g hm
  rw [hdet, ← Real.exp_nat_mul, Real.exp_eq_one_iff] at hdet₂
  exact (mul_eq_zero.mp hdet₂).resolve_left (by norm_num)

/-- On the complementary split space of a closed-chamber point, the ambient
minimal half-sum agrees with the half-sum in the zero Levi. -/
def ZeroLeviRhoStatement : Prop :=
  ∀ (P₀ : ParabolicPair R) (hmin : P₀.IsMinimal) (H : P₀.splitPart),
    (∀ α ∈ P₀.positiveRoots, 0 ≤ α H) → ∀ T : P₀.splitPart,
    let P := P₀.chamberPointParabolic hmin H
    let hle := P₀.chamberPointParabolic_splitPart_le hmin H
    P.splitProj (T : 𝔸) = 0 →
      P₀.rho T = (P₀.zeroLeviMinimalPair P hmin hle).rho (P₀.zeroLeviSplitProjection P hmin hle T)

theorem zeroLeviRho : ZeroLeviRhoStatement (R := R) := by
  classical
  intro P₀ hmin H hH T P hle hT
  let Q := P₀.zeroLeviMinimalPair P hmin hle
  let π := P₀.zeroLeviSplitProjection P hmin hle
  change P₀.rho T = Q.rho (π T)
  have hπ : Function.Surjective π := by
    intro Y
    refine ⟨⟨Y, Y.property.1⟩, Subtype.ext ?_⟩
    change (Y : 𝔸) - P.splitProj Y = Y
    rw [LinearMap.mem_ker.mp Y.property.2, sub_zero]
  rw [P₀.rho_apply, Q.rho_apply]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun α => 0 < α H),
    P₀.sum_nonvanishingRoot_eq_zero hmin hH T hT, zero_add]
  symm
  refine Finset.sum_bij (fun β _ => β.comp π) ?_ ?_ ?_ ?_
  · intro β hβ
    have hβ' := Q.positiveRoots_finite.mem_toFinset.mp hβ
    have h := (zeroLeviMinimalPositiveRoots P₀ P hmin hle (β.comp π)).mpr ⟨β, hβ', rfl⟩
    exact Finset.mem_filter.mpr ⟨P₀.positiveRoots_finite.mem_toFinset.mpr h.1,
      fun hp => hp.ne' h.2⟩
  · intro β _ γ _ h
    exact LinearMap.ext fun Y => by
      obtain ⟨X, rfl⟩ := hπ Y
      exact LinearMap.congr_fun h X
  · intro α hα
    obtain ⟨ha, hp⟩ := Finset.mem_filter.mp hα
    have ha' := P₀.positiveRoots_finite.mem_toFinset.mp ha
    have hzero := le_antisymm (le_of_not_gt hp) (hH α ha')
    obtain ⟨β, hβ, he⟩ := (zeroLeviMinimalPositiveRoots P₀ P hmin hle α).mp ⟨ha', hzero⟩
    exact ⟨β, Q.positiveRoots_finite.mem_toFinset.mpr hβ, he⟩
  · intro β hβ
    have hβ' := Q.positiveRoots_finite.mem_toFinset.mp hβ
    rw [P₀.rootSpace_zeroLeviMinimalPair P hmin hle hβ'.1.1]
    rfl

end Langlands.RealReductive.ParabolicPair
