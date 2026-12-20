import Langlands.Endoscopy.Weighted.LieInertiaBoundary
import Langlands.Ngo.Endoscopy.WeylComponents

/-! # The based action of inertia on the endoscopic datum of a matching torus -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open Nonstandard ConnectedCentreDatum Langlands.Ngo Multiplicative SemidirectProduct

universe u v t

section
variable (D : BasedDatum) (κ : DualTorus D) (b : (kappaRootDatum D κ).Base)
  {Γ : Type*} [Group Γ] (w : Γ →* D.datum.weylGroup)
  (hκ : ∀ σ, FixesDualPoint D κ (w σ))

/-- Inertia for an unramified ambient datum has trivial based component. Its
Weyl coordinate stabilizes the endoscopic parameter. -/
def lieInertiaStabilizer : Γ →* kappaStabilizer D κ :=
  (inl.comp w).codRestrict _ (fun σ => by
    rw [mem_kappaStabilizer, MonoidHom.comp_apply, extendedAut, lift_inl]
    apply MonoidHom.ext
    intro y
    exact hκ σ y.toAdd)

/-- The action on the based endoscopic root datum, obtained by correcting the
matching torus action by the Weyl group of the endoscopic roots. -/
def lieBasedAction : Γ →* basedAutomorphisms (kappaRootDatum D κ) b :=
  (kappaOH D κ b).comp ((kappaWeylProjection D κ b).comp (lieInertiaStabilizer D κ w hκ))

private theorem extendedAut_of_kappaOH_one (p : KappaPi0 D κ b)
    (hp : kappaOH D κ b p = 1) : extendedAut D p.val.val = 1 := by
  apply RootPairing.Equiv.weightHom_injective D.datum
  rw [map_one]
  change (extendedAut D (kappaTheta D κ b p)).weightEquiv = 1
  rw [← kappaOH_weight, hp]
  ext x
  rfl

/-- An inertia element acts trivially on the based endoscopic datum exactly
when its Weyl action belongs to the reflection subgroup of the dual roots
trivial at the parameter. -/
theorem lieBasedAction_eq_one_iff (σ : Γ) :
    lieBasedAction D κ b w hκ σ = 1 ↔ w σ ∈ dualRootWeyl D κ := by
  let g := lieInertiaStabilizer D κ w hκ σ
  change kappaOH D κ b (kappaWeylProjection D κ b g) = 1 ↔
    w σ ∈ Subgroup.closure _
  rw [← kappaWeyl_range]
  constructor
  · intro h
    obtain ⟨z, hz⟩ := (kappaProduct_bijective D κ b).2 g
    rw [← hz, kappaWeylProjection_product] at h
    refine ⟨z.left, Subtype.ext ?_⟩
    have he := congrArg (fun a : kappaStabilizer D κ => extendedAut D a.val) hz
    change extendedAut D (inl (kappaWeyl D κ z.left) * z.right.val.val) =
      extendedAut D (inl (w σ)) at he
    rw [map_mul, extendedAut_of_kappaOH_one D κ b z.right h, mul_one,
      extendedAut, lift_inl, lift_inl] at he
    exact he
  · rintro ⟨u, hu⟩
    have hg : g ∈ (kappaWeylProjection D κ b).ker := by
      rw [kappaWeylProjection_ker]
      exact ⟨u, Subtype.ext (congrArg inl hu)⟩
    rw [MonoidHom.mem_ker.mp hg, map_one]

/-- The ramification test only uses the action on the based datum. -/
theorem lieBasedAction_ne_one_iff :
    lieBasedAction D κ b w hκ ≠ 1 ↔ ∃ σ, w σ ∉ dualRootWeyl D κ := by
  rw [Ne, MonoidHom.ext_iff, not_forall]
  exact exists_congr fun σ => not_congr (lieBasedAction_eq_one_iff D κ b w hκ σ)

end

section
variable (D : BasedDatum.{u,v,v})

/-- Restriction to the original torus and to the auxiliary central torus
determines a linear map on the enlarged cocharacter lattice. -/
theorem lieAuxiliary_ext (f g : Y D →ₗ[ℤ] Y D)
    (he : ∀ y, f (embed D y) = g (embed D y))
    (hc : ∀ y : Module.Dual ℤ D.X, f ((LinearMap.snd ℤ (Q D) D.X).dualMap y) =
      g ((LinearMap.snd ℤ (Q D) D.X).dualMap y)) : f = g := by
  apply LinearMap.ext
  intro y
  apply LinearMap.ext
  intro x
  obtain ⟨a, ha⟩ := (Module.evalEquiv ℤ (X D)).surjective ((Module.Dual.eval ℤ (X D) x).comp f)
  obtain ⟨b, hb⟩ := (Module.evalEquiv ℤ (X D)).surjective ((Module.Dual.eval ℤ (X D) x).comp g)
  have eq (z : Y D) (hz : f z = g z) : z a = z b := by
    change Module.evalEquiv ℤ (X D) a z = Module.evalEquiv ℤ (X D) b z
    rw [ha, hb, LinearMap.comp_apply, LinearMap.comp_apply, hz]
  have e : a = b := by
    apply (pullbackEquiv D).injective
    apply Subtype.ext
    apply Prod.ext
    · apply D.datum.toPerfPair.injective
      apply LinearMap.ext
      exact fun z => eq (embed D z) (he z)
    · apply (Module.evalEquiv ℤ D.X).injective
      apply LinearMap.ext
      exact fun z => eq _ (hc z)
  rw [e] at ha
  exact DFunLike.congr_fun (ha.symm.trans hb) y

/-- A Weyl action on the original cocharacters and trivial action on the
auxiliary centre force the canonical Weyl action on the enlargement. -/
theorem lieAuxiliary_weyl (f : Y D →ₗ[ℤ] Y D) (w : D.datum.weylGroup)
    (he : ∀ y, f (embed D y) = embed D (w.val.coweightMap y))
    (hc : ∀ y : Module.Dual ℤ D.X, f ((LinearMap.snd ℤ (Q D) D.X).dualMap y) =
      (LinearMap.snd ℤ (Q D) D.X).dualMap y) :
    f = (weylEquiv D w).val.coweightMap := by
  apply lieAuxiliary_ext D
  · exact fun y => (he y).trans (embed_weyl D w y)
  · intro y
    rw [hc]
    apply LinearMap.ext
    intro x
    let z := (LinearMap.snd ℤ (Q D) D.X).dualMap y
    change (datum D).toLinearMap x z =
      (datum D).toLinearMap x ((weylEquiv D w).val.coweightEquiv z)
    rw [← (weylEquiv D w).val.toLinearMap_weightEquiv]
    exact congrArg y (snd_weyl D w x).symm

end
end Langlands.Endoscopy.Weighted
