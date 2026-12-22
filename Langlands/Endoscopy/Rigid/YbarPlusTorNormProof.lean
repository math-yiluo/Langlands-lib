import Langlands.Endoscopy.Rigid.TateNakayamaStatement
import Langlands.GroupScheme.Torus.RationalCocharacterLift

/-! # Fact 4.1 of Kaletha 2016: norm-zero representatives of `Ȳ_{+,tor}` -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Rigid

open TwistedConjugacy StableOrbit ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.TorusPointsTensorGalois
open scoped _root_.CategoryTheory.MonObj

universe u

namespace YbarPlusTorNorm

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

/-- The norm `N_{E/F} = ∑_{τ ∈ Γ_{E/F}} τ` on `X_*(S)`, using chosen representatives of the
classes of `Γ_{E/F}`. -/
def levelNorm (i : Level F K) (S : CommGroupScheme (Spec (CommRingCat.of F))) :
    Ylat F K S →ₗ[ℤ] Ylat F K S :=
  ∑ τ : i.Quot, LocalDuality.torusAction F K S (Quotient.out τ)

theorem levelNorm_apply (i : Level F K) (S : CommGroupScheme (Spec (CommRingCat.of F)))
    (x : Ylat F K S) :
    levelNorm i S x = ∑ τ : i.Quot, LocalDuality.torusAction F K S (Quotient.out τ) x :=
  LinearMap.sum_apply _ _ _

/-- If `N = Gal(K/E)` acts trivially, the norm is invariant under the Galois action. -/
theorem levelNorm_torusAction (i : Level F K) (S : CommGroupScheme (Spec (CommRingCat.of F)))
    (hi : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K S, LocalDuality.torusAction F K S σ m = m)
    (σ : K ≃ₐ[F] K) (x : Ylat F K S) :
    levelNorm i S (LocalDuality.torusAction F K S σ x) = levelNorm i S x := by
  rw [levelNorm_apply, levelNorm_apply]
  refine Fintype.sum_equiv (Equiv.mulRight (σ : i.Quot)) _ _ (fun τ => ?_)
  rw [Equiv.coe_mulRight, ← Module.End.mul_apply, ← map_mul]
  have hmem : (Quotient.out τ * σ)⁻¹ * Quotient.out (τ * (σ : i.Quot)) ∈
      (i.subgroup : Subgroup (K ≃ₐ[F] K)) := by
    rw [← QuotientGroup.eq, QuotientGroup.mk_mul, QuotientGroup.out_eq', QuotientGroup.out_eq']
  have h := hi _ hmem x
  calc LocalDuality.torusAction F K S (Quotient.out τ * σ) x =
      LocalDuality.torusAction F K S (Quotient.out τ * σ)
        (LocalDuality.torusAction F K S
          ((Quotient.out τ * σ)⁻¹ * Quotient.out (τ * (σ : i.Quot))) x) := by rw [h]
    _ = _ := by rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

/-- The norm kills `I Y`. -/
theorem levelNorm_eq_zero_of_mem {S Sbar : CommGroupScheme (Spec (CommRingCat.of F))}
    (q : S ⟶ Sbar) (i : Level F K)
    (hi : ∀ σ : K ≃ₐ[F] K, σ ∈ (i.subgroup : Subgroup (K ≃ₐ[F] K)) →
      ∀ m : Ylat F K Sbar, LocalDuality.torusAction F K Sbar σ m = m)
    {x : Ylat F K Sbar} (hx : x ∈ augmentationImage (K := K) q) : levelNorm i Sbar x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨σ, y, rfl⟩ := hx
    rw [map_sub, levelNorm_torusAction i Sbar hi, sub_self]
  | zero => exact map_zero _
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul a x _ hx => rw [map_zsmul, hx, smul_zero]

omit [IsGalois F K] in
/-- Surjectivity of `q` on `K`-points, transported to the `K`-points of the base change. -/
theorem baseChange_surjective (X : TorusObject F) (hX : X.IsValid K)
    (t : Lie.AffinePoints (baseChanged F K X.Sbar).toGrp K) :
    ∃ s : Lie.AffinePoints (baseChanged F K X.S).toGrp K,
      s ≫ (CommGroupScheme.groupHom
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map X.q)).hom.hom = t := by
  obtain ⟨s', hs'⟩ := hX.surjective (Lie.affineBaseChangeEquiv F K X.Sbar.toGrp K t)
  refine ⟨(Lie.affineBaseChangeEquiv F K X.S.toGrp K).symm s', ?_⟩
  apply (Lie.affineBaseChangeEquiv F K X.Sbar.toGrp K).injective
  have h := affineBaseChangeEquiv_comp_baseChange F K (CommGroupScheme.groupHom X.q)
    ((Lie.affineBaseChangeEquiv F K X.S.toGrp K).symm s')
  rw [MulEquiv.apply_symm_apply] at h
  exact h.trans hs'

end YbarPlusTorNorm

open YbarPlusTorNorm in
/-- Kaletha 2016, Fact 4.1, first assertion. -/
theorem ybarPlusTorNorm : YbarPlusTorNormStatement.{u} := by
  intro F K _ _ _ _ X hX i hi
  have hSK : IsTorus (baseChanged F K X.S).toGrp := IsTorus.baseChange (K := K) hX.isTorus
  have hSbarK : IsTorus (baseChanged F K X.Sbar).toGrp :=
    IsTorus.baseChange (K := K) hX.isTorus_bar
  have htf : Module.IsTorsionFree ℤ (Ylat F K X.Sbar) :=
    RationalCocharacterLift.torsionFree_cocharacterLattice K hSbarK
  refine ⟨fun y => ?_, fun ybar hybar => ?_⟩
  · obtain ⟨ybar, hy⟩ := Submodule.Quotient.mk_surjective _ y.val
    refine ⟨ybar, hy, ?_⟩
    obtain ⟨a, ha⟩ := (Submodule.mem_torsion_iff y.val).mp y.property
    rw [← hy, Submonoid.smul_def] at ha
    have hmem : (a : ℤ) • ybar ∈ augmentationImage (K := K) X.q := by
      rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_smul]
      exact ha
    have h0 := levelNorm_eq_zero_of_mem X.q i hi hmem
    rw [map_zsmul, smul_eq_zero_iff_right (nonZeroDivisors.coe_ne_zero a)] at h0
    rw [← levelNorm_apply]
    exact h0
  · rw [← levelNorm_apply] at hybar
    rw [Submodule.mem_torsion_iff]
    by_cases hK : ∃ c : Kˣ, c ≠ 1
    · obtain ⟨m, lam, hm, hlam⟩ := RationalCocharacterLift.exists_cocharacterMapInt_eq_smul K
        ((CommGroupScheme.baseChange (algebraBaseMap F K)).map X.q) hSK hSbarK
        (baseChange_surjective X hX) hK ybar
      have hq : latticeMap (K := K) X.q lam = m • ybar := hlam
      have hcard : (Fintype.card i.Quot : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      refine ⟨⟨(Fintype.card i.Quot : ℤ) * m,
        mem_nonZeroDivisors_of_ne_zero (mul_ne_zero hcard hm)⟩, ?_⟩
      rw [Submonoid.smul_def]
      change ((Fintype.card i.Quot : ℤ) * m) • YbarPlus.mk X.q ybar = 0
      rw [YbarPlus.mk, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      have hsum : ((Fintype.card i.Quot : ℤ) * m) • ybar =
          ∑ τ : i.Quot, (latticeMap (K := K) X.q lam -
            LocalDuality.torusAction F K X.Sbar (Quotient.out τ) (latticeMap (K := K) X.q lam)) +
          levelNorm i X.Sbar (latticeMap (K := K) X.q lam) := by
        rw [Finset.sum_sub_distrib, levelNorm_apply, sub_add_cancel, Finset.sum_const,
          Finset.card_univ, hq, mul_smul, natCast_zsmul]
      have hN0 : levelNorm i X.Sbar (latticeMap (K := K) X.q lam) = 0 := by
        rw [hq, map_zsmul, hybar, smul_zero]
      rw [hsum, hN0, add_zero]
      refine Submodule.sum_mem _ (fun τ _ => ?_)
      rw [← neg_sub]
      exact Submodule.neg_mem _ (Submodule.subset_span ⟨Quotient.out τ, lam, rfl⟩)
    · push Not at hK
      have hσ : ∀ σ : K ≃ₐ[F] K, σ = 1 := by
        intro σ
        ext x
        by_cases hx : x = 0
        · rw [hx, map_zero, AlgEquiv.one_apply]
        · have h1 := hK (Units.mk0 x hx)
          have : x = 1 := by simpa using congrArg Units.val h1
          rw [this, map_one, AlgEquiv.one_apply]
      have hcard : (Fintype.card i.Quot : ℤ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      refine ⟨⟨(Fintype.card i.Quot : ℤ), mem_nonZeroDivisors_of_ne_zero hcard⟩, ?_⟩
      rw [Submonoid.smul_def]
      change (Fintype.card i.Quot : ℤ) • YbarPlus.mk X.q ybar = 0
      rw [YbarPlus.mk, ← Submodule.Quotient.mk_smul, natCast_zsmul]
      have hN : levelNorm i X.Sbar ybar = Fintype.card i.Quot • ybar := by
        rw [levelNorm_apply, ← Finset.card_univ, ← Finset.sum_const]
        refine Finset.sum_congr rfl (fun τ _ => ?_)
        rw [hσ (Quotient.out τ), map_one, Module.End.one_apply]
      rw [← hN, hybar, Submodule.Quotient.mk_zero]

end Langlands.Endoscopy.Rigid
