import Langlands.Endoscopy.Weighted.ReferenceWeilInertia
import Langlands.Endoscopy.Weighted.ReferencePowerScalar
import Langlands.Endoscopy.Weighted.UnramifiedStage

/-! # The cycle of geometric Frobenius on an unramified field -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.WeylCup.IsWeilProjection
open LocalGalois.Separable Weil.Local.SepClosed PrimeDescent Multiplicative

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {W : Type} [Group W]
local notation "Ω" => SeparableClosure F
variable {p : W →* Gal(SeparableClosure F/F)} (d : IsWeilProjection p) (P : UnramifiedStage F)

include d in
theorem dense : DenseRange p := by
  have h : (fun w => localProjection F Ω (d.equiv w)) = p := funext d.projection
  rw [← h]
  exact (localProjection_denseRange F Ω).comp d.equiv.surjective.denseRange
    (localProjection F Ω).continuous

theorem inertia_trivial (w : W) (hw : d.degree w = 1) : (p w).restrictNormal P.K = 1 := by
  obtain ⟨g,rfl⟩ := (d.range w).mp hw
  rw [d.projected]
  refine AlgEquiv.ext fun v => ?_
  apply (algebraMap P.K Ω).injective
  rw [AlgEquiv.restrictNormal_commutes,AlgEquiv.one_apply]
  exact g.commutes ⟨v.val,P.le_inertia v.property⟩

/-- The restriction to an unramified stage only sees the integral degree. -/
theorem restrict_degree (w : W) :
    (p w).restrictNormal P.K = (p d.φ).restrictNormal P.K ^ (d.degree w).toAdd := by
  have hi : d.degree (w / d.φ ^ (d.degree w).toAdd) = 1 := by
    rw [map_div,map_zpow,d.lift,← ofAdd_zsmul,zsmul_eq_mul,mul_one,Int.cast_id,
      ofAdd_toAdd,div_self']
  have h := d.inertia_trivial P _ hi
  change AlgEquiv.restrictNormalHom P.K (p _) = 1 at h
  rw [map_div,map_zpow,map_div,map_zpow,div_eq_one] at h
  exact h

theorem generates (σ : Gal(P.K/F)) : σ ∈ Subgroup.zpowers ((p d.φ).restrictNormal P.K) := by
  have hs : Function.Surjective (AlgEquiv.restrictNormalHom P.K : Gal(Ω/F) →* Gal(P.K/F)) :=
    AlgEquiv.restrictNormalHom_surjective Ω
  have h := hs.denseRange.comp d.dense (InfiniteGalois.restrictNormalHom_continuous P.K)
  obtain ⟨w,rfl⟩ := denseRange_discrete.mp h σ
  exact Subgroup.mem_zpowers_iff.mpr ⟨_,(d.restrict_degree P w).symm⟩

variable {n : ℕ} (h : Module.finrank F P.K = n)

/-- The cyclic coordinate in which the restriction of the chosen geometric
Frobenius lift occurs at one. -/
def cyclic (h : Module.finrank F P.K = n) : Multiplicative (ZMod n) ≃* Gal(P.K/F) :=
  zmodMulEquivOfGenerator (d.generates P) ((IsGalois.card_aut_eq_finrank F P.K).trans h)

theorem cyclic_degree (w : W) :
    (d.cyclic P h).symm ((p w).restrictNormal P.K) = ofAdd ((d.degree w).toAdd : ZMod n) := by
  rw [d.restrict_degree P]
  exact zmodMulEquivOfGenerator_symm_apply_zpow _ _ _

theorem cyclic_pow (i : ℕ) : d.cyclic P h (ofAdd (i : ZMod n)) = (p (d.φ ^ i)).restrictNormal P.K := by
  change _ = AlgEquiv.restrictNormalHom P.K (p _)
  rw [map_pow,map_pow]
  simpa only [Int.cast_natCast,zpow_natCast] using! zmodMulEquivOfGenerator_apply_ofAdd_intCast
    (d.generates P) ((IsGalois.card_aut_eq_finrank F P.K).trans h) (i : ℤ)

include h in
theorem finite_degree [NeZero n] : ExtendsLocally p (fun w => (d.degree w).toAdd % (n : ℤ)) := by
  have hl : IsLocallyConstant (AlgEquiv.restrictNormalHom P.K : Gal(Ω/F) →* Gal(P.K/F)) :=
    (IsLocallyConstant.iff_continuous _).mpr (InfiniteGalois.restrictNormalHom_continuous P.K)
  refine ⟨_, hl.comp (fun σ => (((d.cyclic P h).symm σ).toAdd.val : ℤ)), fun w => ?_⟩
  change (((d.cyclic P h).symm ((p w).restrictNormal P.K)).toAdd.val : ℤ) = _
  rw [d.cyclic_degree,toAdd_ofAdd,ZMod.val_intCast]

include h in
theorem prod_cycle [NeZero n] {A : Type*} [CommMonoid A] (v : Gal(P.K/F) → A) :
    (∏ i ∈ Finset.range n, v ((p (d.φ ^ i)).restrictNormal P.K)) = ∏ σ, v σ := by
  let e : Fin n ≃ Gal(P.K/F) := (ZMod.finEquiv n).toEquiv.trans
    (ofAdd.trans (d.cyclic P h).toEquiv)
  have he (i : Fin n) : e i = (p (d.φ ^ i.val)).restrictNormal P.K := by
    rw [← d.cyclic_pow P h]
    have hi : ZMod.finEquiv n i = (i.val : ZMod n) := by
      have hv : ∀ (m : ℕ) [NeZero m] (j : Fin m), (ZMod.finEquiv m j).val = j.val := by
        rintro (_ | m) _ j
        · exact Fin.elim0 j
        · rfl
      rw [← hv n i, ZMod.natCast_zmod_val]
    exact congrArg (fun x => d.cyclic P h (ofAdd x)) hi
  rw [← e.prod_comp v,← Fin.prod_univ_eq_prod_range]
  simp only [he]

end Langlands.Endoscopy.Weighted.WeylCup.IsWeilProjection
