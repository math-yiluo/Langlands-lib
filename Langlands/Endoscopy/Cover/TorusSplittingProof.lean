import Langlands.Endoscopy.Cover.TorusSplitting
import Langlands.Endoscopy.Cover.DualPullbackProof

/-! # The evaluation splitting and its uniqueness -/

noncomputable section
namespace Langlands.Endoscopy.Cover

universe u v w r s

/-- Transpose a discrete family of unitary characters into the compact dual. -/
theorem transpose_unitary {B U : Type*} [CommGroup B] [TopologicalSpace B]
    [DiscreteTopology B] [CommGroup U] [TopologicalSpace U]
    (F : B →* (U →ₜ* ℂˣ)) (h : ∀ b u, ‖(F b u : ℂ)‖ = 1) :
    ∃ θ : U →ₜ* PontryaginDual B, ∀ u b, Circle.toUnits (θ u b) = F b u := by
  let L (u : U) : B →* ℂˣ :=
    { toFun := fun b => F b u
      map_one' := by rw [map_one]; rfl
      map_mul' := fun a b => by rw [map_mul]; rfl }
  let θ (u : U) : PontryaginDual B :=
    ⟨Langlands.Group.UnitaryCharacterExtension.toCircle (L u) (fun b => h b u),
      continuous_of_discreteTopology⟩
  have hθ : ∀ u b, Circle.toUnits (θ u b) = F b u := fun _ _ => Units.ext rfl
  refine ⟨{ toFun := θ, map_one' := ?_, map_mul' := ?_, continuous_toFun := ?_ }, hθ⟩
  · apply PontryaginDual.ext
    intro b
    exact Circle.ext (congrArg Units.val (map_one (F b)))
  · intro u v
    apply PontryaginDual.ext
    intro b
    exact Circle.ext (congrArg Units.val (map_mul (F b) u v))
  apply ContinuousMonoidHom.continuous_of_continuous_uncurry
  apply continuous_prod_of_discrete_right.mpr
  intro b
  exact (Units.continuous_val.comp (F b).continuous).subtype_mk _

variable {Γ M N : Type u} [Group Γ] [TopologicalSpace Γ] [AddCommGroup M] [AddCommGroup N]
  {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
  (f : Representation.IntertwiningMap τ ρ)
  {W : Type v} [Group W] [TopologicalSpace W] (q : W →ₜ* Γ)
  {Y : Type w} [CommGroup Y] (a : Y →* HyperCocycle f)

/-- The correction is a product of images of compact sets. -/
theorem corrected_bounded [CompactSpace Γ] (x : FamilyPairs f q a) :
    IsBoundedCochain (correctedCocycle f q a x).val := by
  obtain ⟨V,hV,hb⟩ := (BoundedPairs.rep ρ q x.val.1).property.1
  let c := analyticCorrection f (a x.val.2)
  refine ⟨(fun z : AnalyticDual ρ × Γ => analyticPull f z.1 * c z.2) '' (V ×ˢ Set.univ),
    (hV.prod isCompact_univ).image (((analyticPull f).continuous.comp continuous_fst).mul
      (c.continuous.comp continuous_snd)), fun w => ?_⟩
  exact ⟨((BoundedPairs.rep ρ q x.val.1).val.2 w,q w), ⟨hb w,Set.mem_univ _⟩,rfl⟩

/-- On the kernel of the indexed differential the correction is just restriction. -/
theorem corrected_kernel (k : (familyIndex f q a).ker) (w : W) :
    (correctedCocycle f q a k.val).val w =
      analyticPull f ((kernelCocycle ρ q (forgetIndex f q a k)).val w) := by
  change analyticPull f ((BoundedPairs.rep ρ q k.val.val.1).val.2 w) *
    analyticCorrection f (a k.val.val.2) (q w) = _
  rw [show k.val.val.2 = 1 from k.property, map_one a]
  exact mul_one _

/-- The unique lift with the evaluations in Construction 2.3.1. -/
theorem torusSplitting : TorusSplittingStatement.{u,v,w,r,s} := by
  intro Γ M N _ _ _ _ _ ρ τ f W _ _ q Y _ _ _ a T _ _ _ _ _ U _ _ L J d hL hd hJ hn
  obtain ⟨hl,he,-⟩ := dualPullbackExact _ _ T (familyIndex f q a) (familyLLC f q a L hL)
    (family_surjective f q a hd)
  refine ⟨hl,he,corrected_bounded f q a,?_⟩
  obtain ⟨θ,hθ⟩ := transpose_unitary (J.comp (correctedCocycle f q a))
    (fun x => (hJ.2.2 _).mp (corrected_bounded f q a x))
  have hmem (u : U) : (d u,θ u) ∈ dualPullback (familyIndex f q a) (familyLLC f q a L hL) := by
    intro k
    have hm := hn (kernelCocycle ρ q (forgetIndex f q a k)) (correctedCocycle f q a k.val)
      (corrected_kernel f q a k) u
    exact Circle.ext (congrArg Units.val ((hθ u k.val).trans hm))
  let σ := (d.toMonoidHom.prod θ.toMonoidHom).codRestrict
    (dualPullback (familyIndex f q a) (familyLLC f q a L hL)) hmem
  refine ⟨σ, ⟨(d.continuous.prodMk θ.continuous).subtype_mk _, rfl, hθ⟩, ?_⟩
  intro σ' hσ'
  apply MonoidHom.ext
  intro u
  apply Subtype.ext
  refine Prod.ext (DFunLike.congr_fun hσ'.2.1 u) ?_
  apply PontryaginDual.ext
  intro x
  exact Circle.ext (congrArg Units.val ((hσ'.2.2 u x).trans (hθ u x).symm))

end Langlands.Endoscopy.Cover
