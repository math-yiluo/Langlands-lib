import Langlands.Endoscopy.Cover.LabelTransition
import Langlands.Endoscopy.Cover.HyperCocycleProof

/-! # Changing a representative in the full torus presentation -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Cover

open Langlands.GroupTheory

universe u v r s

section Pushout

variable {K A G : Type*} [CommGroup K] [Group A] [Group G]
  [TopologicalSpace K] [TopologicalSpace A] (E : GroupExtension K A G)
  (hc : E.inl.range ≤ Subgroup.center A) {n : ℕ}
  (x y : K →ₜ* rootsOfUnity n ℂ) (μ : A →ₜ* rootsOfUnity n ℂ)

private theorem changeMap (h : ∀ k, μ (E.inl k) = (y k)⁻¹ * x k) :
    ∃ F : FinitePushout E hc x →ₜ* FinitePushout E hc y, ∀ z a,
      F (centralPushoutQuotient E hc (centreCharacter x) (z,a)) =
        centralPushoutQuotient E hc (centreCharacter y) (z * μ a,a) := by
  let N := centralPushoutRelation E hc (centreCharacter x)
  let Q := centralPushoutQuotient E hc (centreCharacter y)
  let m : rootsOfUnity n ℂ × A →* rootsOfUnity n ℂ × A :=
    ((MonoidHom.fst _ _) * μ.toMonoidHom.comp (MonoidHom.snd _ _)).prod (MonoidHom.snd _ _)
  have hN : N ≤ (Q.comp m).ker := by
    intro a ha
    obtain ⟨k,rfl⟩ := (mem_centralPushoutRelation E hc (centreCharacter x) a).mp ha
    change Q ((x k)⁻¹ * μ (E.inl k), E.inl k) = 1
    rw [h, mul_left_comm, inv_mul_cancel, mul_one]
    apply (QuotientGroup.eq_one_iff _).mpr
    exact ⟨k,rfl⟩
  have hm : Continuous m := (continuous_fst.mul (μ.continuous.comp continuous_snd)).prodMk
    continuous_snd
  refine ⟨⟨QuotientGroup.lift N (Q.comp m) hN, ?_⟩, fun _ _ => rfl⟩
  exact (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    ((show Continuous Q from QuotientGroup.continuous_mk).comp hm)

private theorem changeEquiv (h : ∀ k, μ (E.inl k) = (y k)⁻¹ * x k) :
    ∃ F : FinitePushout E hc x ≃ₜ* FinitePushout E hc y,
      (∀ z, F ((finiteExtension E hc x).inl z) = (finiteExtension E hc y).inl z) ∧
      (∀ a, (finiteExtension E hc y).rightHom (F a) = (finiteExtension E hc x).rightHom a) ∧
      ∀ a, μ a = 1 → F (toFinitePushout E hc x a) = toFinitePushout E hc y a := by
  obtain ⟨F,hF⟩ := changeMap E hc x y μ h
  obtain ⟨B,hB⟩ := changeMap E hc y x μ⁻¹ (fun k => by
    change (μ (E.inl k))⁻¹ = _
    rw [h, mul_inv_rev, inv_inv])
  let Q := centralPushoutQuotient E hc (centreCharacter x)
  let R := centralPushoutQuotient E hc (centreCharacter y)
  have hl : Function.LeftInverse B F := by
    intro a
    obtain ⟨⟨z,b⟩,rfl⟩ := QuotientGroup.mk'_surjective (centralPushoutRelation E hc
      (centreCharacter x)) a
    change B (F (Q (z,b))) = _
    rw [hF, hB, show μ⁻¹ b = (μ b)⁻¹ from rfl, mul_inv_cancel_right]
    rfl
  have hr : Function.RightInverse B F := by
    intro a
    obtain ⟨⟨z,b⟩,rfl⟩ := QuotientGroup.mk'_surjective (centralPushoutRelation E hc
      (centreCharacter y)) a
    change F (B (R (z,b))) = _
    rw [hB, hF, show μ⁻¹ b = (μ b)⁻¹ from rfl, inv_mul_cancel_right]
    rfl
  let e : FinitePushout E hc x ≃ₜ* FinitePushout E hc y :=
    { toFun := F, invFun := B, left_inv := hl, right_inv := hr, map_mul' := map_mul F,
      continuous_toFun := F.continuous, continuous_invFun := B.continuous }
  refine ⟨e, fun z => ?_, fun a => ?_, fun a ha => ?_⟩
  · change F (Q (z,1)) = R (z,1)
    rw [hF, map_one, mul_one]
  · obtain ⟨⟨z,b⟩,rfl⟩ := QuotientGroup.mk'_surjective (centralPushoutRelation E hc
      (centreCharacter x)) a
    change (finiteExtension E hc y).rightHom (F (Q (z,b))) = _
    rw [hF]
    rfl
  · change F (Q (1,a)) = R (1,a)
    rw [hF, ha, mul_one]

end Pushout

private theorem agreeOnFactors {K A G B I J : Type*} [Group K] [Group A] [Group G]
    [Group B] [Group I] [Group J] (E : GroupExtension K A G) (i : I →* A) (j : J →* A)
    (h : ∀ g, ∃ t b, E.rightHom (i t * j b) = g) (F F' : A →* B)
    (hk : ∀ k, F (E.inl k) = F' (E.inl k)) (hi : ∀ t, F (i t) = F' (i t))
    (hj : ∀ b, F (j b) = F' (j b)) : F = F' := by
  apply MonoidHom.ext
  intro a
  obtain ⟨t,b,hb⟩ := h (E.rightHom a)
  have ha : a * (i t * j b)⁻¹ ∈ E.inl.range := by
    rw [E.range_inl_eq_ker_rightHom, MonoidHom.mem_ker, map_mul, map_inv, hb, mul_inv_cancel]
  obtain ⟨k,hk'⟩ := ha
  rw [mul_inv_eq_iff_eq_mul.mp hk'.symm, map_mul, map_mul F', hk,
    map_mul, map_mul F', hi, hj]

private theorem descendTrivial {K A T U G H : Type*} [Group K] [CommGroup A] [CommGroup T]
    [Group U] [Group G] [Group H] [TopologicalSpace A] [TopologicalSpace H]
    (P : TorusPresentation U H G T) (D : GroupExtension K A T) (σ : U →* A)
    (hσ : D.rightHom.comp σ = P.torusMap) {n : ℕ}
    (χ : A →ₜ* rootsOfUnity n ℂ) (hk : ∀ b, χ (σ b) = 1) :
    ∃ μ : P.CoverGroup D σ hσ →ₜ* rootsOfUnity n ℂ,
      (∀ k, μ ((P.extension D σ hσ).inl k) = χ (D.inl k)) ∧
      (∀ g, μ (P.scLift D σ hσ g) = 1) ∧ ∀ a, μ (P.torusLift D σ hσ a) = χ a := by
  let ψ := χ.toMonoidHom.comp (pullbackFst D.rightHom P.torus)
  let N := (P.relation D σ hσ).range
  have hN : N ≤ ψ.ker := by
    rintro _ ⟨b,rfl⟩
    change χ (σ b)⁻¹ = 1
    rw [map_inv, hk, inv_one]
  let μ := QuotientGroup.lift N ψ hN
  have hμ : Continuous μ := (QuotientGroup.isQuotientMap_mk N).continuous_iff.mpr
    (χ.continuous.comp (continuous_fst.comp continuous_subtype_val))
  exact ⟨⟨μ,hμ⟩, fun _ => rfl, fun _ => map_one χ, fun _ => rfl⟩

section Torus

variable {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  {W : Type v} [Group W] [TopologicalSpace W] {q : W →ₜ* Γ}
  {T U : Type r} [CommGroup T] [CommGroup U] [TopologicalSpace T] [TopologicalSpace U]
  (f : τ.IntertwiningMap ρ) (L : TorusInput ρ q T) (J : TorusInput τ q U)
  (d : U →ₜ* T) (σ : U →* FamilyCover f q (MonoidHom.id _) L.llc L.ordinary)
  {n : ℕ} (p p' : HyperCocycle f) (hp : p ^ n = 1) (hp' : p' ^ n = 1)

private theorem trivialCorrection (x : FamilyPairs f q (MonoidHom.id _)) (hx : x.val.1 = 1)
    (t : DualPoints N) (ht : ∀ δ, HyperCocycle.snd f x.val.2 δ = t * dualAct τ δ t⁻¹) :
    J.llc (correctedCocycle f q (MonoidHom.id _) x) = 1 := by
  rw [← map_one J.llc]
  symm
  apply (J.ordinary.2.1 _ _).mpr
  refine ⟨(AnalyticDual.character τ).symm t, fun w => ?_⟩
  change analyticPull f ((BoundedPairs.rep ρ q x.val.1).val.2 w) *
    (AnalyticDual.character τ).symm (HyperCocycle.snd f x.val.2 (q w)) =
    (AnalyticDual.character τ).symm t * 1 * _
  rw [hx, ht, map_mul, mul_one]
  change (1 : AnalyticDual τ) * _ = _
  rw [one_mul]
  rfl

include hp hp' in
private theorem ratioCharacter
    (hs : IsTorusSplitting f q (MonoidHom.id _) L.llc J.llc d L.ordinary L.lifting σ)
    (he : hyperClass f p = hyperClass f p') :
    ∃ χ : FamilyCover f q (MonoidHom.id _) L.llc L.ordinary →ₜ* rootsOfUnity n ℂ,
      (∀ k, χ ((L.fullRow f).inl k) = (hyperCharacter f p' hp' k)⁻¹ * hyperCharacter f p hp k) ∧
      (∀ t, χ (toFamily f q (MonoidHom.id _) L.llc L.ordinary t) = 1) ∧
      ∀ v, χ (σ v) = 1 := by
  obtain ⟨hz,t,ht⟩ := (hyperClass_eq f p' p).mp he.symm
  let b := p'⁻¹ * p
  have hb : HyperCocycle.fst f b = 1 := by
    unfold b
    rw [map_mul, map_inv, hz, inv_mul_cancel]
  let a := MonoidHom.id (HyperCocycle f)
  let x : FamilyPairs f q a := ⟨(1,b), (map_one (negativeDifferential ρ q)).trans hb.symm⟩
  have hx : x ^ n = 1 := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · exact one_pow n
    · change (p'⁻¹ * p) ^ n = 1
      rw [mul_pow, inv_pow, hp, hp', inv_one, one_mul]
  have hc : J.llc (correctedCocycle f q a x) = 1 := by
    apply trivialCorrection f J x rfl t
    intro δ
    change HyperCocycle.snd f (p'⁻¹ * p) δ = _
    rw [map_mul, map_inv, Pi.mul_apply, Pi.inv_apply, ht]
  let e := dualEvaluation (familyIndex f q a) (familyLLC f q a L.llc L.ordinary) x
  have hu : Continuous Circle.toUnits := Units.isEmbedding_val₀.continuous_iff.mpr continuous_subtype_val
  let χ : FamilyCover f q a L.llc L.ordinary →ₜ* rootsOfUnity n ℂ :=
    { toFun := fun y => ⟨Circle.toUnits (e y), (mem_rootsOfUnity _ _).mpr (by
        change Circle.toUnits (y.val.2 x) ^ n = 1
        rw [← map_pow, ← map_pow, hx, map_one, map_one])⟩
      map_one' := Subtype.ext (map_one (Circle.toUnits.comp e.toMonoidHom))
      map_mul' := fun u v => Subtype.ext (map_mul (Circle.toUnits.comp e.toMonoidHom) u v)
      continuous_toFun := (hu.comp e.continuous).subtype_mk _ }
  refine ⟨χ, fun k => ?_, fun u => ?_, fun v => ?_⟩
  · apply Subtype.ext
    change Circle.toUnits (k (p'⁻¹ * p)) = (Circle.toUnits (k p'))⁻¹ * Circle.toUnits (k p)
    rw [map_mul, map_inv, map_mul, map_inv]
  · apply Subtype.ext
    change Circle.toUnits (u.val.2 1) = 1
    rw [map_one, map_one]
  · apply Subtype.ext
    change Circle.toUnits ((σ v).val.2 x) = 1
    rw [hs.2.2, hc]
    rfl

end Torus

private theorem comparePresentation {K A T U G H S : Type*} [CommGroup K] [CommGroup A]
    [CommGroup T] [Group U] [Group G] [Group H] [Group S]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace H]
    (P : TorusPresentation U H G T) (D : GroupExtension K A T) (σ : U →* A)
    (hσ : D.rightHom.comp σ = P.torusMap) (j₀ : S →* A)
    (hsurj : Function.Surjective (D.rightHom.comp j₀))
    (hc : (P.extension D σ hσ).inl.range ≤ Subgroup.center _) {n : ℕ}
    (x x' : K →ₜ* rootsOfUnity n ℂ) (χ : A →ₜ* rootsOfUnity n ℂ)
    (hχ : ∀ k, χ (D.inl k) = (x' k)⁻¹ * x k) (ht : ∀ t, χ (j₀ t) = 1)
    (hu : ∀ v, χ (σ v) = 1) :
    let E := P.extension D σ hσ
    let i := P.scLift D σ hσ
    let j := (P.torusLift D σ hσ).comp j₀
    let R := finiteExtension E hc x
    let R' := finiteExtension E hc x'
    let a := toFinitePushout E hc x
    let a' := toFinitePushout E hc x'
    ∃! F : FinitePushout E hc x ≃ₜ* FinitePushout E hc x',
      (∀ z, F (R.inl z) = R'.inl z) ∧
      (∀ y, R'.rightHom (F y) = R.rightHom y) ∧
      (∀ g, F (a (i g)) = a' (i g)) ∧
      ∀ t, F (a (j t)) = a' (j t) := by
  intro E i j R R' a a'
  obtain ⟨μ,hμ,hi,hj⟩ := descendTrivial P D σ hσ χ hu
  obtain ⟨F,hF,hbase,hfix⟩ := changeEquiv E hc x x' μ (fun k => (hμ k).trans (hχ k))
  have hgi : ∀ g, F (a (i g)) = a' (i g) := fun g => hfix _ (hi g)
  have hgj : ∀ t, F (a (j t)) = a' (j t) := fun t => hfix _ ((hj _).trans (ht t))
  refine ⟨F, ⟨hF,hbase,hgi,hgj⟩, ?_⟩
  rintro F' ⟨hk,-,hi',hj'⟩
  have hg : ∀ g, ∃ b t, R.rightHom (a (i b) * a (j t)) = g := by
    intro g
    obtain ⟨z,rfl⟩ := P.row.rightHom_surjective g
    obtain ⟨t,ht'⟩ := hsurj (P.torus z)
    let b : P.torus.ker := ⟨z * (P.sectionHom (P.torus z))⁻¹, by
      rw [MonoidHom.mem_ker, map_mul, map_inv,
        show P.torus (P.sectionHom (P.torus z)) = P.torus z from DFunLike.congr_fun P.rightInverse _,
        mul_inv_cancel]⟩
    refine ⟨b,t,?_⟩
    rw [map_mul]
    change P.row.rightHom (z * (P.sectionHom (P.torus z))⁻¹) *
      P.row.rightHom (P.sectionHom (D.rightHom (j₀ t))) = _
    change D.rightHom (j₀ t) = _ at ht'
    rw [ht', ← map_mul, inv_mul_cancel_right]
  have hFF := agreeOnFactors R (a.comp i) (a.comp j) hg F'.toMulEquiv.toMonoidHom
    F.toMulEquiv.toMonoidHom (fun k => (hk k).trans (hF k).symm)
      (fun b => (hi' b).trans (hgi b).symm) (fun t => (hj' t).trans (hgj t).symm)
  exact DFunLike.ext _ _ fun u => DFunLike.congr_fun hFF u

/-- Evaluation at the boundary pair identifies the two finite covers. -/
theorem labelTransition : LabelTransitionStatement.{u,v,r,s} := by
  intro Γ M N _ _ _ _ ρ τ W _ _ q T U G H _ _ _ _ _ _ _ P f L J d σ hσ hs
    D E i j hc n _ p p' hp hp' he x x' R R' a a'
  refine Exists.elim (ratioCharacter f L J d σ p p' hp hp' hs he) fun χ hχ => ?_
  exact comparePresentation P D σ hσ (toFamily f q (MonoidHom.id _) L.llc L.ordinary).toMonoidHom
    L.row.rightHom_surjective hc x x' χ hχ.1 hχ.2.1 hχ.2.2

end Langlands.Endoscopy.Cover
