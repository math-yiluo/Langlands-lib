import Langlands.Endoscopy.Weighted.LeviDiscriminant
import Langlands.Endoscopy.Weighted.JordanDeterminant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # Proof of the discriminant factorization along a parabolic decomposition -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

universe s l m

namespace LeviDiscriminant

variable {F : Type*} [Field F]

/-- The determinant modulo the kernel is invariant under conjugation by a
linear equivalence. -/
theorem detModuloKernel_conj {V W : Type*} [AddCommGroup V] [Module F V] [AddCommGroup W]
    [Module F W] (A : Module.End F V) (e : V ≃ₗ[F] W) :
    detModuloKernel ((e : V →ₗ[F] W) ∘ₗ A ∘ₗ (e.symm : W →ₗ[F] V)) = detModuloKernel A := by
  set A' : Module.End F W := (e : V →ₗ[F] W) ∘ₗ A ∘ₗ (e.symm : W →ₗ[F] V) with hA'
  have hker : A.ker.map (e : V →ₗ[F] W) = A'.ker := by
    ext w
    simp only [Submodule.mem_map, LinearMap.mem_ker, hA', LinearMap.comp_apply,
      LinearEquiv.coe_coe]
    constructor
    · rintro ⟨v, hv, rfl⟩
      simp [hv]
    · intro hw
      exact ⟨e.symm w, by simpa using hw, by simp⟩
  let E := Submodule.Quotient.equiv A.ker A'.ker e hker
  unfold detModuloKernel
  refine Eq.trans ?_ (LinearMap.det_conj _ E)
  congr 1
  ext w
  simp [E, hA']

/-- On a product with an injective second factor, the determinant modulo the
kernel is the product of the determinant modulo the kernel of the first factor
and the determinant of the second factor. -/
theorem detModuloKernel_prodMap {V₁ V₂ : Type*} [AddCommGroup V₁] [Module F V₁]
    [AddCommGroup V₂] [Module F V₂] [FiniteDimensional F V₁] [FiniteDimensional F V₂]
    (A : Module.End F V₁) (C : Module.End F V₂) (hC : Function.Injective C) :
    detModuloKernel (A.prodMap C) = detModuloKernel A * LinearMap.det C := by
  have hker : (A.prodMap C).ker = A.ker.prod ⊥ := by
    rw [LinearMap.ker_prodMap, LinearMap.ker_eq_bot.mpr hC]
  let ψ : V₁ × V₂ →ₗ[F] (V₁ ⧸ A.ker) × V₂ := A.ker.mkQ.prodMap LinearMap.id
  have hψ : (A.prodMap C).ker ≤ LinearMap.ker ψ := by
    rw [hker]
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    simp only [LinearMap.mem_ker, ψ, LinearMap.prodMap_apply, Submodule.mkQ_apply,
      LinearMap.id_apply, Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero]
    exact ⟨ha, hb⟩
  let φ := (A.prodMap C).ker.liftQ ψ hψ
  have hφ : Function.Bijective φ := by
    constructor
    · rw [← LinearMap.ker_eq_bot]
      apply Submodule.ker_liftQ_eq_bot
      rintro ⟨a, b⟩ h
      simp only [LinearMap.mem_ker, ψ, LinearMap.prodMap_apply, Submodule.mkQ_apply,
        LinearMap.id_apply, Prod.mk_eq_zero, Submodule.Quotient.mk_eq_zero] at h
      rw [hker]
      exact ⟨h.1, h.2⟩
    · rintro ⟨q, b⟩
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective A.ker q
      exact ⟨Submodule.Quotient.mk (a, b), rfl⟩
  let E := LinearEquiv.ofBijective φ hφ
  unfold detModuloKernel
  rw [← LinearMap.det_prodMap]
  refine (LinearMap.det_conj _ E).symm.trans ?_
  congr 1
  refine LinearMap.ext fun p => ?_
  obtain ⟨q, rfl⟩ := E.surjective p
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  induction q using Submodule.Quotient.induction_on with
  | H v =>
    obtain ⟨a, b⟩ := v
    rfl

/-- `lieDiscriminant` is invariant under Lie algebra equivalences. -/
theorem lieDiscriminant_lieEquiv {L₁ L₂ : Type*} [LieRing L₁] [LieAlgebra F L₁] [LieRing L₂]
    [LieAlgebra F L₂] (φ : L₁ ≃ₗ⁅F⁆ L₂) (y : L₁) :
    lieDiscriminant F (φ y) = lieDiscriminant F y := by
  change detModuloKernel (LieAlgebra.ad F L₂ (φ y)) = detModuloKernel (LieAlgebra.ad F L₁ y)
  have h : LieAlgebra.ad F L₂ (φ y) = ((φ : L₁ ≃ₗ[F] L₂) : L₁ →ₗ[F] L₂) ∘ₗ
      LieAlgebra.ad F L₁ y ∘ₗ (((φ : L₁ ≃ₗ[F] L₂).symm : L₂ ≃ₗ[F] L₁) : L₂ →ₗ[F] L₁) := by
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := (φ : L₁ ≃ₗ[F] L₂).surjective w
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
      LieAlgebra.ad_apply]
    exact (φ.map_lie y v).symm
  rw [h, detModuloKernel_conj]

end LeviDiscriminant

open LeviDiscriminant

theorem leviDiscriminant : LeviDiscriminantStatement.{s, l, m} := by
  refine ⟨fun φ y => lieDiscriminant_lieEquiv φ y, ?_⟩
  intro F _ 𝔤 _ _ _ 𝔩 _ _ e n nBar he hcompl hdisj z B hker hB hnu hnuBar hn hnBar
  have : FiniteDimensional F 𝔩 := FiniteDimensional.of_injective (e : 𝔩 →ₗ[F] 𝔤) he
  set A := LieAlgebra.ad F 𝔤 (e z) with hA
  set R := LinearMap.range (e : 𝔩 →ₗ[F] 𝔤) with hR
  let Al : Module.End F 𝔩 := LieAlgebra.ad F 𝔩 z
  let An := A.restrict hn
  let Av := A.restrict hnBar
  let j : 𝔩 × (n × nBar) →ₗ[F] 𝔤 := (e : 𝔩 →ₗ[F] 𝔤).coprod (n.subtype.coprod nBar.subtype)
  have hj : Function.Bijective j := by
    constructor
    · rw [injective_iff_map_eq_zero]
      rintro ⟨a, b, c⟩ h
      change e a + ((b : 𝔤) + c) = 0 at h
      have hbc : (b : 𝔤) + c ∈ n ⊔ nBar := Submodule.add_mem_sup b.2 c.2
      have ha : e a = 0 := by
        have h' : e a = -((b : 𝔤) + c) := eq_neg_of_add_eq_zero_left h
        refine (Submodule.disjoint_def.mp hcompl.disjoint) _ (LinearMap.mem_range_self _ a) ?_
        rw [h']
        exact (n ⊔ nBar).neg_mem hbc
      rw [ha, zero_add] at h
      have hb : (b : 𝔤) = 0 := by
        refine (Submodule.disjoint_def.mp hdisj) _ b.2 ?_
        rw [eq_neg_of_add_eq_zero_left h]
        exact nBar.neg_mem c.2
      rw [hb, zero_add] at h
      exact Prod.ext (he (ha.trans (map_zero e).symm))
        (Prod.ext (Subtype.ext hb) (Subtype.ext h))
    · intro y
      have hy : y ∈ R ⊔ (n ⊔ nBar) := by
        rw [hcompl.sup_eq_top]
        exact Submodule.mem_top
      obtain ⟨y₁, hy₁, s', hs, rfl⟩ := Submodule.mem_sup.mp hy
      obtain ⟨a, rfl⟩ := LinearMap.mem_range.mp hy₁
      obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.mp hs
      exact ⟨(a, ⟨b, hb⟩, ⟨c, hc⟩), rfl⟩
  let E := LinearEquiv.ofBijective j hj
  have hconj : A = (E : _ →ₗ[F] 𝔤) ∘ₗ (Al.prodMap (An.prodMap Av)) ∘ₗ
      (E.symm : 𝔤 →ₗ[F] _) := by
    refine LinearMap.ext fun y => ?_
    obtain ⟨⟨a, b, c⟩, rfl⟩ := E.surjective y
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change A (e a + ((b : 𝔤) + c)) = e (Al a) + (((An b : n) : 𝔤) + ((Av c : nBar) : 𝔤))
    rw [map_add, map_add]
    congr 1
    change ⁅e z, e a⁆ = e ⁅z, a⁆
    exact (e.map_lie z a).symm
  have hinj : Function.Injective (An.prodMap Av) := by
    have key : ∀ y ∈ n ⊔ nBar, A y = 0 → y = 0 := fun y hy hAy =>
      (Submodule.disjoint_def.mp hcompl.disjoint) y (hker y hAy) hy
    rw [injective_iff_map_eq_zero]
    rintro ⟨b, c⟩ h
    simp only [LinearMap.prodMap_apply, Prod.mk_eq_zero] at h
    have hb : (b : 𝔤) = 0 :=
      key b (Submodule.mem_sup_left b.2) (congrArg Subtype.val h.1)
    have hc : (c : 𝔤) = 0 :=
      key c (Submodule.mem_sup_right c.2) (congrArg Subtype.val h.2)
    exact Prod.ext (Subtype.ext hb) (Subtype.ext hc)
  have hdisc : lieDiscriminant F (e z) =
      lieDiscriminant F z * LinearMap.det An * LinearMap.det Av := by
    change detModuloKernel A = detModuloKernel Al * _ * _
    rw [hconj, detModuloKernel_conj, detModuloKernel_prodMap _ _ hinj,
      LinearMap.det_prodMap, mul_assoc]
  have hdual : LinearMap.det Av = (-1) ^ Module.finrank F n * LinearMap.det An := by
    let ψ : n →ₗ[F] Module.Dual F nBar := B.compl₁₂ n.subtype nBar.subtype
    let φ : nBar →ₗ[F] Module.Dual F n := ψ.flip
    have hφinj : Function.Injective φ := by
      rw [injective_iff_map_eq_zero]
      intro c hc
      refine Subtype.ext (hnuBar c c.2 fun a ha => ?_)
      exact LinearMap.congr_fun hc ⟨a, ha⟩
    have hψinj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro a ha
      refine Subtype.ext (hnu a a.2 fun c hc => ?_)
      exact LinearMap.congr_fun ha ⟨c, hc⟩
    have hrank : Module.finrank F nBar = Module.finrank F (Module.Dual F n) := by
      refine le_antisymm (LinearMap.finrank_le_finrank_of_injective hφinj) ?_
      rw [Subspace.dual_finrank_eq]
      calc Module.finrank F n ≤ Module.finrank F (Module.Dual F nBar) :=
            LinearMap.finrank_le_finrank_of_injective hψinj
        _ = Module.finrank F nBar := Subspace.dual_finrank_eq
    have hφbij : Function.Bijective φ :=
      ⟨hφinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp hφinj⟩
    let Φ := LinearEquiv.ofBijective φ hφbij
    have hrel : Av = (Φ.symm : Module.Dual F n →ₗ[F] nBar) ∘ₗ (-An.dualMap) ∘ₗ
        (Φ.symm.symm : nBar →ₗ[F] Module.Dual F n) := by
      refine LinearMap.ext fun c => Φ.injective ?_
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_symm,
        LinearEquiv.apply_symm_apply]
      refine LinearMap.ext fun a => ?_
      change B (a : 𝔤) (A c) = -(B (A a) (c : 𝔤))
      rw [hA, LieAlgebra.ad_apply, LieAlgebra.ad_apply, hB, neg_neg]
    rw [hrel, LinearMap.det_conj, ← neg_one_smul F An.dualMap, LinearMap.det_smul,
      LinearMap.det_dualMap, Subspace.dual_finrank_eq]
  have h1 : lieDiscriminant F (e z) =
      lieDiscriminant F z * (-1) ^ Module.finrank F n * LinearMap.det An ^ 2 := by
    rw [hdisc, hdual]
    ring
  refine ⟨h1, ?_⟩
  intro _ _ _
  unfold lieDiscriminantFactor
  rw [h1, map_mul, map_mul, map_pow, map_pow, AbsoluteValue.map_neg, map_one, one_pow,
    mul_one, Real.sqrt_mul (AbsoluteValue.nonneg _ _),
    Real.sqrt_sq (AbsoluteValue.nonneg _ _)]

end Langlands.Endoscopy.Weighted
