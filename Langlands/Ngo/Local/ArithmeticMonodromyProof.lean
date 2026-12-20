import Langlands.Ngo.Local.ArithmeticMonodromy
import Langlands.Ngo.GoodCharacteristicProof

/-! # The datum action determined by a geometric cameral lift -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard
open Langlands.LinearAlgebra
open Filter _root_.Topology

universe u v t

namespace ArithmeticMonodromy

variable {K : Type u} [Field K] (D : BasedDatum.{v,u,u})
  (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
  (x : toralAlgebra K D.X →ₐ[K] GeometricClosure K)
  {Γ : Type t} [Group Γ] (σ : Γ →* RingAut (GeometricClosure K))
  (k : Γ →* RingAut K) (δ : Γ →* D.datum.Aut)
  (hb : ∀ γ, TameBaseCompatible (k γ).toRingHom (σ γ).toRingHom)
  (ha : ∀ γ f, PowerSeries.map (k γ).toRingHom (a f) =
    a (invariantTransport K D.datum (δ γ)
      (@invariantScalarMap K K _ _ (k γ).toRingHom.toAlgebra _ _ _ _ _ D.datum f)))

include hb in
private theorem onConstants (γ : Γ) (c : K) :
    algebraMap K (GeometricClosure K) (k γ c) = σ γ (algebraMap K (GeometricClosure K) c) := by
  have h := DFunLike.congr_fun (hb γ) (PowerSeries.C c)
  rw [RingHom.comp_apply, PowerSeries.map_C] at h
  exact h

private theorem cancel (γ : Γ) (z : GeometricClosure K) : σ γ (σ γ⁻¹ z) = z := by
  rw [← RingAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, RingAut.one_apply]

include hb ha in
private theorem translate (hx : IsCameralLift a x) (γ : Γ) :
    ∃ y, IsCameralLift a y ∧
      ∀ m, y (toralLinear K ((δ γ).weightMap m)) = σ γ (x (toralLinear K m)) := by
  let s := @toralScalarMap K K _ _ (k γ⁻¹).toRingHom.toAlgebra D.X _
  let d := toralTransport K D.datum (δ γ⁻¹)
  let y : toralAlgebra K D.X →ₐ[K] GeometricClosure K :=
    { toRingHom := (σ γ).toRingHom.comp (x.toRingHom.comp (d.toRingHom.comp s))
      commutes' := by
        intro c
        have hs : s (algebraMap K _ c) = algebraMap K _ (k γ⁻¹ c) :=
          @toralScalarMap_algebraMap K K _ _ (k γ⁻¹).toRingHom.toAlgebra D.X _ c
        change σ γ (x (d (s (algebraMap K _ c)))) = _
        rw [hs, d.commutes, x.commutes, onConstants σ k hb, cancel] }
  refine ⟨y, ?_, ?_⟩
  · intro f
    let f' := invariantTransport K D.datum (δ γ⁻¹)
      (@invariantScalarMap K K _ _ (k γ⁻¹).toRingHom.toAlgebra _ _ _ _ _ D.datum f)
    change σ γ (x f'.val) = algebraMap (PowerSeries K) (GeometricClosure K) (a f)
    have he : x f'.val = algebraMap (PowerSeries K) (GeometricClosure K) (a f') := hx f'
    have he' : a f' = PowerSeries.map (k γ⁻¹).toRingHom (a f) := (ha _ f).symm
    have h := DFunLike.congr_fun (hb γ⁻¹) (a f)
    rw [RingHom.comp_apply, RingHom.comp_apply] at h
    rw [he, he', h]
    exact cancel σ γ _
  · intro m
    have hs (n : D.X) : s (toralLinear K n) = toralLinear K n :=
      @toralScalarMap_linear K K _ _ (k γ⁻¹).toRingHom.toAlgebra D.X _ n
    change σ γ (x (d (s (toralLinear K ((δ γ).weightMap m))))) = _
    rw [hs]
    dsimp only [d]
    rw [toralTransport_linear, map_inv]
    change σ γ (x (toralLinear K ((δ γ).weightEquiv.symm ((δ γ).weightEquiv m)))) = _
    rw [LinearEquiv.symm_apply_apply]

private theorem element (γ : Γ) (y : toralAlgebra K D.X →ₐ[K] GeometricClosure K)
    (hy : ∀ m, y (toralLinear K ((δ γ).weightMap m)) = σ γ (x (toralLinear K m)))
    (horb : ∃! w : D.datum.weylGroup, x.comp (toralAction K D.datum w) = y) :
    ∃! B : D.datum.Aut, B * (δ γ)⁻¹ ∈ D.datum.weylGroup ∧
      ∀ m, σ γ (x (toralLinear K m)) = x (toralLinear K (B.weightMap m)) := by
  obtain ⟨w, hw, hu⟩ := horb
  refine ⟨w.val * δ γ, ⟨?_, ?_⟩, ?_⟩
  · rw [mul_inv_cancel_right]
    exact w.property
  · intro m
    rw [← hy, ← hw, AlgHom.comp_apply, toralAction_linear]
    rfl
  · rintro B ⟨hB, hval⟩
    let v : D.datum.weylGroup := ⟨_, hB⟩
    have hv : v.val * δ γ = B := inv_mul_cancel_right B (δ γ)
    have he : v = w := by
      apply hu
      apply toralAlgHom_ext
      intro n
      obtain ⟨m, rfl⟩ := (δ γ).weightEquiv.surjective n
      change x (toralAction K D.datum v (toralLinear K ((δ γ).weightMap m))) =
        y (toralLinear K ((δ γ).weightMap m))
      rw [toralAction_linear, hy, hval, ← hv]
      rfl
    exact hv.symm.trans (congrArg (fun g : D.datum.weylGroup => g.val * δ γ) he)

private theorem coset_mul {a b d e : D.datum.Aut} (ha : a * d⁻¹ ∈ D.datum.weylGroup)
    (hb : b * e⁻¹ ∈ D.datum.weylGroup) : a * b * (d * e)⁻¹ ∈ D.datum.weylGroup := by
  have h := D.datum.weylGroup.mul_mem ha (conjugate_mem_weylGroup_aut D.datum d _ hb)
  rw [← mul_assoc, ← mul_assoc, inv_mul_cancel_right] at h
  rwa [mul_inv_rev, ← mul_assoc, mul_assoc a b]

private theorem coset_conj (w : D.datum.weylGroup) {B d : D.datum.Aut}
    (h : B * d⁻¹ ∈ D.datum.weylGroup) : w.val⁻¹ * B * w.val * d⁻¹ ∈ D.datum.weylGroup := by
  have h₁ := D.datum.weylGroup.mul_mem (D.datum.weylGroup.inv_mem w.property) h
  rw [← mul_assoc] at h₁
  have h₂ := D.datum.weylGroup.mul_mem h₁ (conjugate_mem_weylGroup_aut D.datum d _ w.property)
  rwa [← mul_assoc, ← mul_assoc, inv_mul_cancel_right] at h₂

private theorem locallyConstant [TopologicalSpace Γ] (p : D.X → GeometricClosure K)
    (A : Γ →* D.datum.Aut)
    (hs : ∀ γ, A γ * (δ γ)⁻¹ ∈ D.datum.weylGroup ∧
      ∀ m, σ γ (p m) = p ((A γ).weightMap m))
    (hu : ∀ γ (B : D.datum.Aut), B * (δ γ)⁻¹ ∈ D.datum.weylGroup →
      (∀ m, σ γ (p m) = p (B.weightMap m)) → B = A γ)
    (hd : IsLocallyConstant ⇑δ) (hp : ∀ m, IsLocallyConstant (fun γ => σ γ (p m))) :
    IsLocallyConstant ⇑A := by
  let _ := finite_weylGroup D.datum
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro γ
  have hall : ∀ᶠ g in 𝓝 γ, ∀ w : D.datum.weylGroup,
      A g = w.val * δ γ → A g = A γ := by
    apply eventually_all.mpr
    intro w
    by_cases he : w.val * δ γ = A γ
    · exact Eventually.of_forall fun _ h => h.trans he
    have hn : ¬ ∀ m, σ γ (p m) = p ((w.val * δ γ).weightMap m) := by
      intro h
      apply he
      apply hu γ _ _ h
      rw [mul_inv_cancel_right]
      exact w.property
    obtain ⟨m, hm⟩ := not_forall.mp hn
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp (hp m) γ] with g hg
    intro h
    exact (hm (hg.symm.trans ((hs g).2 m |>.trans (by rw [h])))).elim
  filter_upwards [hall, (IsLocallyConstant.iff_eventually_eq _).mp hd γ] with g hg he
  apply hg ⟨_, (hs g).1⟩
  change A g = A g * (δ g)⁻¹ * δ γ
  rw [he, inv_mul_cancel_right]

end ArithmeticMonodromy

open ArithmeticMonodromy

theorem arithmeticMonodromy : ArithmeticMonodromyStatement.{u,v,t} := by
  intro K _ D a x hx h horb Γ _ N iN σ k δ hσ hδ hb ha
  let p := fun m => x (toralLinear K m)
  have he (γ : Γ) : ∃! B : D.datum.Aut, B * (δ γ)⁻¹ ∈ D.datum.weylGroup ∧
      ∀ m, σ γ (p m) = p (B.weightMap m) := by
    obtain ⟨y, hy, hv⟩ := translate D a x σ k δ hb ha hx γ
    exact element D x σ δ γ y hv (horb y hy)
  let A : Γ →* D.datum.Aut :=
    { toFun := fun γ => (he γ).choose
      map_one' := by
        symm
        apply (he 1).choose_spec.2
        rw [map_one, map_one, inv_one, one_mul]
        exact ⟨D.datum.weylGroup.one_mem, fun _ => rfl⟩
      map_mul' := by
        intro g r
        symm
        apply (he (g * r)).choose_spec.2
        rw [map_mul, map_mul]
        refine ⟨coset_mul D (he g).choose_spec.1.1 (he r).choose_spec.1.1, ?_⟩
        intro m
        rw [RingAut.mul_apply, (he r).choose_spec.1.2, (he g).choose_spec.1.2]
        rfl }
  have hs (γ : Γ) : A γ * (δ γ)⁻¹ ∈ D.datum.weylGroup ∧
      ∀ m, σ γ (p m) = p ((A γ).weightMap m) := (he γ).choose_spec.1
  have hu (γ : Γ) (B : D.datum.Aut) (hB : B * (δ γ)⁻¹ ∈ D.datum.weylGroup)
      (hv : ∀ m, σ γ (p m) = p (B.weightMap m)) : B = A γ :=
    (he γ).choose_spec.2 B ⟨hB, hv⟩
  refine ⟨A, ⟨hs, ?_, ?_, ?_⟩, ?_⟩
  · intro i
    symm
    apply hu
    · rw [hδ, inv_one, mul_one]
      exact (cameralMonodromy D.datum x h i).property
    · intro m
      rw [hσ]
      have hm := monodromy_spec (LaurentSeries K) (toralAction K D.datum) x h i (toralLinear K m)
      rw [toralAction_linear] at hm
      exact hm
  · intro _
    exact ArithmeticMonodromy.locallyConstant D σ δ p A hs hu
  · intro w γ B
    constructor
    · rintro ⟨hB, hv⟩
      have heq : w.val * B * w.val⁻¹ = A γ := by
        apply hu
        · simpa only [Subgroup.coe_inv, inv_inv] using coset_conj D w⁻¹ hB
        · intro m
          obtain ⟨n, rfl⟩ := w.val.weightEquiv.surjective m
          have e : (w.val * B * w.val⁻¹) * w.val = w.val * B :=
            inv_mul_cancel_right _ _
          exact (hv n).trans (congrArg (fun b : D.datum.Aut => p (b.weightMap n)) e.symm)
      rw [← heq, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel_right]
    · rintro rfl
      refine ⟨coset_conj D w (hs γ).1, ?_⟩
      intro m
      have e : w.val * (w.val⁻¹ * A γ * w.val) = A γ * w.val := by
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul]
      exact ((hs γ).2 (w • m)).trans (congrArg (fun b : D.datum.Aut => p (b.weightMap m)) e.symm)
  · intro A' hA'
    exact MonoidHom.ext fun γ => hu γ _ (hA'.1 γ).1 (hA'.1 γ).2

end Langlands.Ngo.Local
