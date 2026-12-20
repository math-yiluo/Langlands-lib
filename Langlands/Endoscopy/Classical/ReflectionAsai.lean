import Langlands.Endoscopy.Classical.ReflectionPure
import Langlands.Endoscopy.Classical.ReflectionLevi
import Langlands.Endoscopy.Classical.ReflectionMixed

/-! # Signed tensor induction on a quadratic Weil tower -/

noncomputable section
namespace Langlands.Endoscopy.ClassicalReflection.Tower
open Matrix Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure
open NonabelianSystem.DeligneHenniart
open scoped Classical

universe u
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F} {k : ℕ}

private def precomp {U W : Type*} [Group U] [Group W] [TopologicalSpace U] [TopologicalSpace W]
    (ι : U →* W) (hc : Continuous ι) (X : LRep nonarchimedean W k) :
    LRep nonarchimedean U k := by
  refine ⟨X.val.comp (ι.prodMap (MonoidHom.id SL₂)), fun u => X.property.1 (ι u),
    X.property.2.1.comp hc, ?_⟩
  intro i j
  obtain ⟨q,hq⟩ := X.property.2.2 i j
  refine ⟨q, fun d => ?_⟩
  change (X.val (ι 1,d)).val i j = _
  rw [map_one]
  exact hq d

variable (n : ℕ) (h : Module.finrank F.Carrier E.field = 2) (w : base F) (hw : w ∉ sub F E)
  (φ : LRep nonarchimedean (weilSubgroup F E) k)

private def asaiHom : LHom nonarchimedean (base F) (k*k) :=
  let l : UnitaryExtension.Lift (langlands F E) := ⟨(index_langlands F E).trans h, (w,1), hw⟩
  let s : UnitaryExtension.Section (langlands F E) l.index n := ⟨SemidirectProduct.inr, fun _ => rfl⟩
  let a := Unitary.ofSection l (φ.val.comp (project F E)) s
  coordinateHom (flatten k k) (a.pureRep l.c l.outside)

private theorem asaiHom_act (x : LSource nonarchimedean (base F)) (Z : Sq (Fin k)) :
    flatten k k (Unitary.asai ((index_langlands F E).trans h) (w,1) hw (-(Unitary.pinned n).ε)
      (φ.val.comp (project F E)) x Z) = (asaiHom n h w hw φ x).val *ᵥ flatten k k Z := by
  let l : UnitaryExtension.Lift (langlands F E) := ⟨(index_langlands F E).trans h, (w,1), hw⟩
  let s : UnitaryExtension.Section (langlands F E) l.index n := ⟨SemidirectProduct.inr, fun _ => rfl⟩
  let a := Unitary.ofSection l (φ.val.comp (project F E)) s
  change _ = (coordinateHom (flatten k k) (a.pureRep l.c l.outside) x).val *ᵥ flatten k k Z
  rw [← coordinateHom_act]
  change _ = flatten k k (Unitary.asai a.index l.c l.outside (-(Unitary.pinned n).ε) a.first x Z)
  rw [show a.first = _ from Unitary.first_ofSection l (φ.val.comp (project F E)) s]

set_option maxHeartbeats 800000 in
private theorem asaiHom_isL : IsL (asaiHom n h w hw φ) := by
  let ι := nestedWeilEquiv F (baseExtension F) E bot_le
  let X := precomp ι.toMulEquiv.toMonoidHom ι.continuous φ
  have hi := (index_sub F E).trans h
  let _ := Subgroup.normal_of_index_eq_two hi
  let c := MulAut.conjNormal (H := sub F E) w
  have hc : Continuous c := continuous_induced_rng.mpr
    ((continuous_const.mul continuous_subtype_val).mul continuous_const)
  refine isL_of_squares (sub F E).subtype (IsOpen.isOpenEmbedding_subtypeVal
    (nestedWeil_open F (baseExtension F) E))
    (fun v => ⟨⟨_, Subgroup.sq_mem_of_index_two hi v⟩, rfl⟩) _
    (tensorL X (precomp c.toMonoidHom hc X)) ?_
  intro u d
  apply Units.ext
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨Z,rfl⟩ := (flatten k k).surjective v
  rw [← asaiHom_act]
  unfold Unitary.asai
  split
  · rw [flatten_tensor]
    have e : (w,(1:SL₂)) * ((sub F E).subtype u,d) * (w,1)⁻¹ = ((c u).val,d) := by
      apply Prod.ext
      · rfl
      · simp
    have he (hp) : project F E ⟨(w,(1:SL₂)) * ((sub F E).subtype u,d) * (w,1)⁻¹,hp⟩ =
        (ι (c u),d) := congrArg (project F E) (show _ = (⟨((c u).val,d),(c u).property⟩ : langlands F E) from Subtype.ext e)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, he]
    rfl
  · rename_i hn
    exact False.elim (hn u.property)

/-- Signed Asai parameter with the sign of the pure grade for residual dimension `n`. -/
def asaiL : LRep nonarchimedean (base F) (k*k) :=
  ⟨asaiHom n h w hw φ, asaiHom_isL n h w hw φ⟩

theorem asaiL_act (x : LSource nonarchimedean (base F)) (Z : Sq (Fin k)) :
    flatten k k (Unitary.asai ((index_langlands F E).trans h) (w,1) hw (-(Unitary.pinned n).ε)
      (φ.val.comp (project F E)) x Z) = ((asaiL n h w hw φ).val x).val *ᵥ flatten k k Z :=
  asaiHom_act n h w hw φ x Z

/-- Restriction of a character in the common closure. -/
def restrictChar (E : Extension F) (χ : base F →ₜ* ℂˣ) : weilSubgroup F E →ₜ* ℂˣ where
  toMonoidHom := χ.toMonoidHom.comp (Subgroup.inclusion (weilSubgroup_antitone F (baseExtension F) E bot_le))
  continuous_toFun := χ.continuous.comp (continuous_subtype_val.subtype_mk _)

private theorem asai_scalar {Γ : Type*} [Group Γ] {H : Subgroup Γ} (hi : H.index = 2)
    (t : Γ) (ht : t ∉ H) (δ : ℂ) (g g' : H →* (Sq (Fin k))ˣ) (χ : Γ →* ℂˣ)
    (hg : ∀ y, (g' y).val = (χ y.val).val • (g y).val) (x : Γ) (Z : Sq (Fin k)) :
    Unitary.asai hi t ht δ g' x Z = (χ x ^ 2).val • Unitary.asai hi t ht δ g x Z := by
  unfold Unitary.asai
  split
  · have e : χ x * χ (t*x*t⁻¹) = χ x ^ 2 := by
      rw [map_mul, map_mul, map_inv, mul_comm (χ t), mul_inv_cancel_right, sq]
    rw [hg, hg, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← Units.val_mul, e]
  · have e : χ (x*t⁻¹) * χ (t*x) = χ x ^ 2 := by
      rw [map_mul, map_mul, map_inv, mul_assoc, inv_mul_cancel_left, sq]
    rw [hg, hg, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← Units.val_mul, e]

theorem asaiL_twist (χ : base F →ₜ* ℂˣ) :
    asaiL n h w hw (twistL (restrictChar E χ) φ) = twistL (χ ^ 2) (asaiL n h w hw φ) := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  apply Units.ext
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨Z,rfl⟩ := (flatten k k).surjective v
  rw [← asaiL_act, twist_val, Matrix.smul_mulVec, ← asaiL_act, ← map_smul,
    ContinuousMonoidHom.pow_apply]
  apply congrArg (flatten k k)
  refine asai_scalar _ _ _ _ _ _ (χ.toMonoidHom.comp (weilProj nonarchimedean (base F))) ?_ _ _
  intro y
  exact twist_val _ φ (project F E y)

theorem asaiL_deligne (d : SL₂) :
    (asaiL n h w hw φ).val (1,d) = (tensorL φ φ).val (1,d) := by
  apply Units.ext
  apply Matrix.mulVec_injective
  funext v
  obtain ⟨Z,rfl⟩ := (flatten k k).surjective v
  rw [← asaiL_act]
  unfold Unitary.asai
  split
  · rw [flatten_tensor]
    have he (hp) : project F E ⟨(w,(1:SL₂)) * (1,d) * (w,1)⁻¹,hp⟩ = (1,d) := by
      have e : (w,(1:SL₂)) * (1,d) * (w,1)⁻¹ = (1,d) := by
        apply Prod.ext <;> simp
      exact congrArg (project F E) (show _ = (⟨(1,d),(sub F E).one_mem⟩ : langlands F E) from Subtype.ext e)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, he]
    rfl
  · rename_i hn
    exact False.elim (hn (sub F E).one_mem)

theorem asaiL_monodromy (Z : Sq (Fin k)) :
    flatten k k (deligneMonodromy φ * Z + Z * (deligneMonodromy φ)ᵀ) =
      deligneMonodromy (asaiL n h w hw φ) *ᵥ flatten k k Z := by
  have er : rootAction (asaiL n h w hw φ) = rootAction (tensorL φ φ) :=
    funext fun z => congrArg Units.val (asaiL_deligne n h w hw φ (deligneRoot z))
  have e : deligneMonodromy (asaiL n h w hw φ) = deligneMonodromy (tensorL φ φ) := by
    unfold deligneMonodromy
    rw [er]
  rw [e, deligneMonodromy_tensorL, Matrix.add_mulVec, ← flatten_tensor, ← flatten_tensor,
    Matrix.one_mul, transpose_one, Matrix.mul_one, map_add]

theorem asaiL_monodromy_twist (χ : base F →ₜ* ℂˣ) :
    deligneMonodromy (asaiL n h w hw (twistL (restrictChar E χ) φ)) =
      deligneMonodromy (asaiL n h w hw φ) := by
  rw [asaiL_twist, deligneMonodromy_twistL]

end Langlands.Endoscopy.ClassicalReflection.Tower
