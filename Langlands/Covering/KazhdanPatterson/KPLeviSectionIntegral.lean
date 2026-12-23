import Langlands.Representation.Unramified.SeparatedBlockHecke
import Langlands.Representation.Induction.ClosedSemidirectFixedVectors

/-! # Spherical convolution with possibly nonsmooth Levi coefficients -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory ClosedSemidirect Hecke Induction Unramified

variable {G V W : Type} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {T : Triple G} (χ : Character T) (K : OpenSubgroup G) (ρ : Representation ℂ T.M V)

/-- A right level-invariant section with the normalized covariance law. -/
def IsFixedSection (f : G → V) : Prop :=
  (∀ (p : T.P) (x : G), f (p.val * x) = χ.inducingRepresentation ρ p (f x)) ∧
    ∀ (k : K) (x : G), f (x * k.val) = f x

namespace IsFixedSection
variable {χ K ρ} {f : G → V} (hf : IsFixedSection χ K ρ f)
  (hK : IsCompact (K : Set G)) (hPK : ∀ g : G, ∃ p : T.P, ∃ k : K, g = (p : G) * k)

include hf hK in
theorem fixed : f 1 ∈ fixedVectors ρ (K.toSubgroup.comap T.M.subtype) := by
  intro j
  have hc := hf.1 (T.sectionM j.val) 1
  rw [Character.covariance_apply, χ.inflation_sectionM, T.projection_sectionM,
    halfModulus_eq_one_of_mem_compactOpen K hK j.property, Units.val_one, one_mul, one_smul,
    mul_one] at hc
  change ρ j.val _ = _
  rw [← hc]
  have e := hf.2 ⟨j.val.val,j.property⟩ 1
  rw [one_mul] at e
  exact e

include hf hK hPK in
theorem smooth (x : G) : f x ∈ smoothVectors ρ := by
  obtain ⟨p,k,rfl⟩ := hPK x
  rw [hf.2,← mul_one p.val,hf.1,Character.covariance_apply]
  have h : f 1 ∈ smoothVectors ρ :=
    ⟨K.comap T.M.subtype continuous_subtype_val,hf.fixed hK⟩
  exact (smoothVectors ρ).smul_mem _ ((smoothSubrepresentation ρ).apply_mem_toSubmodule _ h)

variable [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
  {τ : Representation ℂ T.M W}

include hf hK hPK in
/-- Test a level-invariant section by an algebraic linear functional. The
scalar on the model suffices when maps to that model separate smooth vectors. -/
theorem integral (a : HeckeAlgebra.Corner μ K hK) (c : ℂ)
    (hsep : HasSeparatingIntertwiners (smoothPart ρ) τ)
    (hs : ∀ y : fixedVectors (smoothInduced T.P (χ.inducingRepresentation τ)) K.toSubgroup,
      cornerAction μ _ (smoothInduced_smooth T.P (χ.inducingRepresentation τ)) K hK a y = c • y)
    (x : G) (L : V →ₗ[ℂ] ℂ) :
    (∫ g, a g * L (f (x * g)) ∂μ) = c * L (f x) := by
  let α := χ.inducingRepresentation (smoothPart ρ)
  let β := χ.inducingRepresentation τ
  let F : G → smoothVectors ρ := fun g => ⟨f g,hf.smooth hK hPK g⟩
  have hc (p : T.P) (g : G) : F (p.val * g) = α p (F g) := Subtype.ext (hf.1 p g)
  have hk (k : K) (g : G) : F (g * k.val) = F g := Subtype.ext (hf.2 k g)
  let y := smoothFunctionOf T.P α F hc K hk
  have hy : y ∈ fixedVectors (smoothInduced T.P α) K.toSubgroup :=
    fun k => Subtype.ext (Subtype.ext (funext (hk ⟨k.val,k.property⟩)))
  have hab : HasSeparatingIntertwiners α β := fun z hz =>
    hsep z fun q => hz (χ.covarianceMap T.halfModulus q)
  let t := (HeckeAlgebra.Corner.toBiInvariant μ K hK a).val
  have he : integratedAction μ (smoothInduced T.P α) (smoothInduced_smooth T.P α) t y = c • y := by
    apply sub_eq_zero.mp
    apply separating_smoothInduced hab
    intro q
    have hq : q y ∈ fixedVectors (smoothInduced T.P β) K.toSubgroup := fun k =>
      (Representation.IntertwiningMap.isIntertwining _ _ q k.val y).symm.trans (congrArg q (hy k))
    rw [map_sub,map_smul,integratedAction_intertwiner μ _ (smoothInduced_smooth T.P β),sub_eq_zero]
    exact congrArg Subtype.val (hs ⟨q y,hq⟩)
  let ℓ : SmoothFunctions T.P α →ₗ[ℂ] ℂ :=
    { toFun := fun z => L (eval T.P α z x).val
      map_add' := fun _ _ => L.map_add _ _
      map_smul' := fun _ _ => L.map_smul _ _ }
  have h := congrArg ℓ he
  rw [integratedAction_dual,map_smul,smul_eq_mul] at h
  exact h

end IsFixedSection
end Langlands.KazhdanPatterson
