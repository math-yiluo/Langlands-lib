import Langlands.Endoscopy.Rigid.CorrespondsUnique
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters
import Langlands.Endoscopy.LocalDuality.NormalizerCocycleLiftProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupConjugatorExistence
import Langlands.GroupScheme.Rational.SplitTorusIsogenyCocharacterLinear

/-! # Admissible levels for a class of `Ȳ_{+,tor}` -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open scoped _root_.CategoryTheory.MonObj

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

theorem torusAction_latticeMap {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : S ⟶ Sbar) (σ : K ≃ₐ[F] K) (y : Ylat F K S) :
    LocalDuality.torusAction F K Sbar σ (latticeMap q y) =
      latticeMap q (LocalDuality.torusAction F K S σ y) :=
  cocharacterLattice.galoisRepresentation_postcompose F K q σ y

theorem augmentationImage_le_range {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : S ⟶ Sbar) : augmentationImage (K := K) q ≤ LinearMap.range (latticeMap (K := K) q) := by
  rw [augmentationImage, Submodule.span_le]
  rintro _ ⟨σ, y, rfl⟩
  exact ⟨LocalDuality.torusAction F K S σ y - y, by rw [map_sub, torusAction_latticeMap]⟩

variable [IsGalois F K]

omit [IsGalois F K] in
/-- For a level whose group acts trivially, the action of a representative of `τ · σ` agrees
with that of `τ̃ σ`. -/
theorem torusAction_out_mul {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : Level F K}
    (hN : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K S, LocalDuality.torusAction F K S σ m = m)
    (τ : i.Quot) (g : K ≃ₐ[F] K) (m : Ylat F K S) :
    LocalDuality.torusAction F K S (Quotient.out (τ * (g : i.Quot))) m =
      LocalDuality.torusAction F K S (Quotient.out τ * g) m := by
  have hmk : ((Quotient.out τ * g : K ≃ₐ[F] K) : i.Quot) = ((Quotient.out (τ * (g : i.Quot)) :
      K ≃ₐ[F] K) : i.Quot) := by
    rw [QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
  have hn := QuotientGroup.eq.mp hmk
  have he : Quotient.out (τ * (g : i.Quot)) =
      (Quotient.out τ * g) * ((Quotient.out τ * g)⁻¹ * Quotient.out (τ * (g : i.Quot))) := by
    group
  rw [he, map_mul, Module.End.mul_apply, hN _ hn]

/-- The norm `N_{E/F}` of a level acting trivially kills `σ m - m`. -/
theorem norm_smul_eq {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : Level F K}
    (hN : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K S, LocalDuality.torusAction F K S σ m = m)
    (σ : K ≃ₐ[F] K) (m : Ylat F K S) :
    ∑ τ : i.Quot, LocalDuality.torusAction F K S (Quotient.out τ)
        (LocalDuality.torusAction F K S σ m) =
      ∑ τ : i.Quot, LocalDuality.torusAction F K S (Quotient.out τ) m := by
  calc ∑ τ : i.Quot, LocalDuality.torusAction F K S (Quotient.out τ)
        (LocalDuality.torusAction F K S σ m)
      = ∑ τ : i.Quot, LocalDuality.torusAction F K S (Quotient.out (τ * (σ : i.Quot))) m := by
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [torusAction_out_mul hN, map_mul, Module.End.mul_apply]
    _ = ∑ τ : i.Quot, LocalDuality.torusAction F K S (Quotient.out τ) m :=
        Fintype.sum_equiv (Equiv.mulRight (σ : i.Quot)) _ _ fun _ => rfl

/-- The norm `N_{E/F}` of a level acting trivially on `Ȳ` vanishes on the augmentation image
`I_q Ȳ`. -/
theorem norm_eq_zero_of_mem {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))} (q : S ⟶ Sbar)
    {i : Level F K}
    (hN : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K Sbar, LocalDuality.torusAction F K Sbar σ m = m)
    (v : Ylat F K Sbar) (hv : v ∈ augmentationImage (K := K) q) :
    ∑ τ : i.Quot, LocalDuality.torusAction F K Sbar (Quotient.out τ) v = 0 := by
  rw [augmentationImage] at hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, m, rfl⟩ := hx
    simp only [map_sub, Finset.sum_sub_distrib]
    rw [norm_smul_eq hN, sub_self]
  | zero => simp only [map_zero, Finset.sum_const_zero]
  | add x y _ _ hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy, add_zero]
  | smul r x _ hx => simp only [map_zsmul, ← Finset.smul_sum, hx, smul_zero]

/-- Every class of `Ȳ_{+,tor}` has a representative `ȳ` and a level `(E/F, n)` satisfying the
hypotheses of the lifting property: `E` splits `S̄`, `N_{E/F}(ȳ) = 0` and `n ȳ ∈ q_*(Y)`. -/
theorem exists_lift_level [IsSepClosure F K] {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : S ⟶ Sbar) (hSbar : IsTorus Sbar.toGrp) (y : YbarPlusTor (K := K) q) :
    ∃ (ybar : Ylat F K Sbar) (i : Level F K), YbarPlus.mk q ybar = y.val ∧
      (∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
        LocalDuality.torusAction F K Sbar σ ybar = ybar) ∧
      ∑ τ : i.Quot, LocalDuality.torusAction F K Sbar (Quotient.out τ) ybar = 0 ∧
      (i.order : ℤ) • ybar ∈ LinearMap.range (latticeMap (K := K) q) := by
  obtain ⟨ybar, hy⟩ := Submodule.Quotient.mk_surjective _ y.val
  obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff y.val).mp y.property
  have ha0 : (a : ℤ) ≠ 0 := nonZeroDivisors.coe_ne_zero a
  set k : ℕ := (a : ℤ).natAbs with hk
  have hk0 : 0 < k := Int.natAbs_pos.mpr ha0
  have hmem : ((k : ℕ) : ℤ) • ybar ∈ augmentationImage (K := K) q := by
    have h1 : (a : ℤ) • ybar ∈ augmentationImage (K := K) q := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul, hy]
      exact ha
    rcases Int.natAbs_eq (a : ℤ) with h | h
    · rw [hk, ← h]
      exact h1
    · rw [hk, show ((a : ℤ).natAbs : ℤ) = -(a : ℤ) by omega, neg_smul]
      exact Submodule.neg_mem _ h1
  obtain ⟨L, hL⟩ := LocalDuality.NormalizerCocycleLift.exists_finiteGalois_torusAction_eq F K
    Sbar hSbar
  let N : OpenNormalSubgroup (K ≃ₐ[F] K) :=
    { toOpenSubgroup := ⟨L.toIntermediateField.fixingSubgroup,
        L.toIntermediateField.fixingSubgroup_isOpen⟩
      isNormal' := (InfiniteGalois.normal_iff_isGalois _).mpr inferInstance }
  refine ⟨ybar, ⟨N, (⟨k, hk0⟩ : ℕ+)⟩, hy, fun σ hσ => hL σ hσ ybar, ?_,
    augmentationImage_le_range q hmem⟩
  have h0 := norm_eq_zero_of_mem (i := ⟨N, (⟨k, hk0⟩ : ℕ+)⟩) q (fun σ hσ m => hL σ hσ m) _ hmem
  simp only [map_zsmul, ← Finset.smul_sum] at h0
  have hT := AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) Sbar hSbar
  have htf := hT.torsionFree_cocharacterLattice
  have hreg : IsSMulRegular (Ylat F K Sbar) ((k : ℕ) : ℤ) :=
    Module.IsTorsionFree.isSMulRegular (IsRegular.of_ne_zero (by exact_mod_cast hk0.ne'))
  exact hreg (h0.trans (smul_zero _).symm)

end Langlands.Endoscopy.Rigid
