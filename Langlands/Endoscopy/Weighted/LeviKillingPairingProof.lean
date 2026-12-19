import Langlands.Endoscopy.Weighted.LeviKillingPairing
import Langlands.GroupScheme.Lie.CocharacterGrading
import Langlands.GroupScheme.Lie.SubgroupTangent
import Langlands.GroupScheme.Lie.FiniteDimensional
import Langlands.GroupScheme.Lie.ReductiveLieAlgebraCharZero
import Langlands.GroupScheme.Dynamic.LieProof
import Langlands.GroupScheme.Dynamic.OppositeBaseChange
import Mathlib.Algebra.Lie.CartanCriterion

/-! # Proof that the Killing form pairs opposite unipotent Lie algebras -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry
open scoped GroupScheme.Lie.FieldLie RationalLie CategoryTheory.MonObj

universe u

namespace LeviKillingPairing

/-- In a finite-dimensional Lie algebra over a field of characteristic zero whose radical is its
centre, let `H` act semisimply with integer eigenvalues, the eigenspaces `E n` spanning. An
element of the sum of the positive eigenspaces that is Killing-orthogonal to the sum of the
negative eigenspaces is zero. -/
theorem eq_zero_of_killing_orthogonal {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [LieAlgebra.HasCentralRadical K L] (H : L)
    (E : ℤ → Submodule K L) (hE : ∀ n x, x ∈ E n ↔ ⁅H, x⁆ = (n : K) • x)
    (htop : ⨆ n, E n = ⊤) {a : L} (ha : a ∈ ⨆ n : ℕ, E ((n : ℤ) + 1))
    (horth : ∀ b ∈ ⨆ n : ℕ, E (-((n : ℤ) + 1)), killingForm K L a b = 0) : a = 0 := by
  have orth : ∀ n m : ℤ, n + m ≠ 0 → ∀ x ∈ E n, ∀ y ∈ E m, killingForm K L x y = 0 := by
    intro n m hnm x hx y hy
    have h := LieModule.traceForm_apply_lie_apply' K L L H x y
    rw [(hE n x).1 hx, (hE m y).1 hy, map_smul, LinearMap.smul_apply, map_smul,
      smul_eq_mul, smul_eq_mul] at h
    have h' : ((n + m : ℤ) : K) * LieModule.traceForm K L L x y = 0 := by
      push_cast
      linear_combination h
    rcases mul_eq_zero.mp h' with h0 | h0
    · exact absurd (Int.cast_eq_zero.mp h0) hnm
    · exact h0
  have hall : ∀ y, killingForm K L a y = 0 := by
    intro y
    have hy : y ∈ ⨆ n, E n := htop ▸ Submodule.mem_top
    refine Submodule.iSup_induction E (motive := fun y => killingForm K L a y = 0) hy ?_ ?_ ?_
    · intro m y hym
      by_cases hm : m < 0
      · apply horth
        refine Submodule.mem_iSup_of_mem (-m - 1).toNat ?_
        have hidx : -(((-m - 1).toNat : ℤ) + 1) = m := by omega
        rw [hidx]
        exact hym
      · refine Submodule.iSup_induction (fun n : ℕ => E ((n : ℤ) + 1))
          (motive := fun a' => killingForm K L a' y = 0) ha ?_ ?_ ?_
        · intro n a' ha'
          exact orth _ m (by omega) a' ha' y hym
        · simp
        · intro a₁ a₂ h₁ h₂
          simp [h₁, h₂]
    · simp
    · intro y₁ y₂ h₁ h₂
      simp [h₁, h₂]
  have hcompl : a ∈ LieIdeal.killingCompl K L ⊤ := by
    rw [LieIdeal.mem_killingCompl]
    intro y _
    rw [LieModule.traceForm_comm]
    exact hall y
  have hrad := LieAlgebra.killingCompl_top_le_radical K L hcompl
  rw [LieAlgebra.HasCentralRadical.radical_eq_center] at hrad
  have hHa : ⁅H, a⁆ = 0 := (LieModule.mem_maxTrivSubmodule K L L a).mp hrad H
  have hE' : E = fun n : ℤ => (LieAlgebra.ad K L H).eigenspace (n : K) := by
    funext n
    ext x
    rw [hE, Module.End.mem_eigenspace_iff, LieAlgebra.ad_apply]
  have h0 : a ∈ E 0 := (hE 0 a).2 (by rw [hHa]; simp)
  have hind : iSupIndep E := by
    rw [hE']
    exact (Module.End.eigenspaces_iSupIndep (LieAlgebra.ad K L H)).comp Int.cast_injective
  have hdisj := hind.disjoint_biSup (x := 0) (y := {n : ℤ | 0 < n}) (by simp)
  have hle : (⨆ n : ℕ, E ((n : ℤ) + 1)) ≤ ⨆ i ∈ {n : ℤ | 0 < n}, E i :=
    iSup_le fun n => le_iSup₂_of_le ((n : ℤ) + 1) (by simp) le_rfl
  exact (Submodule.disjoint_def.mp hdisj) a h0 (hle ha)

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

/-- The tangent vector of the opposite cocharacter is the negative of the tangent vector. -/
theorem cocharacterLieVector_opposite (ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) :
    GroupScheme.Lie.cocharacterLieVector (GroupScheme.Dynamic.oppositeCocharacter ν) =
      -GroupScheme.Lie.cocharacterLieVector ν := by
  have hinv : GroupScheme.Lie.targetMap
      (CommGroupScheme.groupHom (GroupScheme.Gm.powerHom (Spec (CommRingCat.of F)) (-1))) F
      (GroupScheme.Lie.gmInfinitesimal 1) = (GroupScheme.Lie.gmInfinitesimal 1)⁻¹ := by
    apply Subtype.ext
    change (GroupScheme.Lie.gmInfinitesimal (k := F) 1).val ≫ _ = _
    rw [GroupScheme.Dynamic.comp_powerHom, zpow_neg_one]
    rfl
  unfold GroupScheme.Lie.cocharacterLieVector GroupScheme.Dynamic.oppositeCocharacter
  have hcomp : GroupScheme.Lie.targetMap
      (CommGroupScheme.groupHom (GroupScheme.Gm.powerHom (Spec (CommRingCat.of F)) (-1)) ≫ ν) F
      (GroupScheme.Lie.gmInfinitesimal 1) =
      GroupScheme.Lie.targetMap ν F (GroupScheme.Lie.targetMap
        (CommGroupScheme.groupHom (GroupScheme.Gm.powerHom (Spec (CommRingCat.of F)) (-1))) F
        (GroupScheme.Lie.gmInfinitesimal 1)) := by
    apply Subtype.ext
    change (GroupScheme.Lie.gmInfinitesimal (k := F) 1).val ≫
        (CommGroupScheme.groupHom (GroupScheme.Gm.powerHom (Spec (CommRingCat.of F)) (-1)) ≫
          ν).hom.hom =
      ((GroupScheme.Lie.gmInfinitesimal (k := F) 1).val ≫
        (CommGroupScheme.groupHom
          (GroupScheme.Gm.powerHom (Spec (CommRingCat.of F)) (-1))).hom.hom) ≫ ν.hom.hom
    rw [Grp.comp_hom_hom, Category.assoc]
  rw [hcomp, hinv, map_inv, ofMul_inv]

/-- In characteristic zero, the `m`-weight space of the opposite cocharacter is the
`(-m)`-weight space of the cocharacter. -/
theorem weightSpace_opposite [CharZero F] [LocallyOfFiniteType G.X.hom]
    (ν : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) (m : ℤ) :
    GroupScheme.weightSpace (GroupScheme.Dynamic.oppositeCocharacter ν)
        (GroupScheme.Gm.powerHom (Spec (CommRingCat.of F)) m) =
      GroupScheme.weightSpace ν (GroupScheme.Gm.powerHom (Spec (CommRingCat.of F)) (-m)) := by
  ext X
  rw [GroupScheme.Lie.mem_weightSpace_powerHom_iff, GroupScheme.Lie.mem_weightSpace_powerHom_iff,
    cocharacterLieVector_opposite, neg_lie, neg_eq_iff_eq_neg, Int.cast_neg, neg_smul]

/-- The image of the Lie algebra of `U_G(χ)` is the sum of the positive weight spaces of `χ`. -/
theorem range_unipotentHom [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (χ : (GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    [IsAffineHom (GroupScheme.Dynamic.Affine.unipotentScheme χ).X.hom] :
    LinearMap.range (GroupScheme.Lie.targetMapLinear
        (GroupScheme.Dynamic.Affine.unipotentHom χ) F) =
      ⨆ n : ℕ, GroupScheme.weightSpace χ
        (GroupScheme.Gm.powerHom (Spec (CommRingCat.of F)) ((n : ℤ) + 1)) := by
  rw [← GroupScheme.SubgroupFunctor.lie_eq_range _ F _
    (GroupScheme.Dynamic.Affine.isRepresentedBy_unipotentHom χ)]
  ext X
  exact (GroupScheme.dynamicLie F G χ X.toMul).2.2

end LeviKillingPairing

set_option maxHeartbeats 2000000 in
open LeviKillingPairing in
theorem leviKillingPairing : LeviKillingPairingStatement.{u} := by
  intro F _ _ G _ _ hG ν ν' hν' _ _
  have : Smooth G.X.hom := hG.smooth
  have := GroupScheme.Lie.hasCentralRadical_of_isConnectedReductive G hG
  subst hν'
  let E : ((GroupScheme.Gm (Spec (CommRingCat.of F))).toGrp ⟶ G) → ℤ →
      Submodule F (RationalLie.Space G) := fun χ n =>
    GroupScheme.weightSpace χ (GroupScheme.Gm.powerHom (Spec (CommRingCat.of F)) n)
  have hE : ∀ χ (n : ℤ) x,
      x ∈ E χ n ↔ ⁅GroupScheme.Lie.cocharacterLieVector χ, x⁆ = (n : F) • x :=
    fun χ n x => GroupScheme.Lie.mem_weightSpace_powerHom_iff χ n x
  have htop : ∀ χ, ⨆ n, E χ n = ⊤ := fun χ => GroupScheme.Lie.iSup_weightSpace_powerHom_eq_top χ
  have hneg : (⨆ n : ℕ, E ν (-((n : ℤ) + 1))) =
      ⨆ n : ℕ, E (GroupScheme.Dynamic.oppositeCocharacter ν) ((n : ℤ) + 1) :=
    iSup_congr fun n => by simp only [E]; rw [weightSpace_opposite]
  have hneg' : (⨆ n : ℕ, E (GroupScheme.Dynamic.oppositeCocharacter ν) (-((n : ℤ) + 1))) =
      ⨆ n : ℕ, E ν ((n : ℤ) + 1) :=
    iSup_congr fun n => by simp only [E]; rw [weightSpace_opposite, neg_neg]
  refine ⟨fun a ha horth => ?_, fun b hb horth => ?_⟩
  · rw [range_unipotentHom] at ha
    refine eq_zero_of_killing_orthogonal _ (E ν) (hE ν) (htop ν) ha fun b hb => horth b ?_
    rw [range_unipotentHom, ← hneg]
    exact hb
  · rw [range_unipotentHom] at hb
    refine eq_zero_of_killing_orthogonal _ (E (GroupScheme.Dynamic.oppositeCocharacter ν))
      (hE _) (htop _) hb fun a ha => ?_
    rw [LieModule.traceForm_comm]
    refine horth a ?_
    rw [range_unipotentHom, ← hneg']
    exact ha

end Langlands.Endoscopy.Weighted
