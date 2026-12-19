import Langlands.Ngo.Local.CameralArc
import Langlands.Ngo.Local.CyclicCentreImage
import Langlands.Ngo.Local.TameTransport
import Langlands.Ngo.ToralScalarExtension
import Langlands.Ngo.ToralTransport
import Mathlib.Topology.LocallyConstant.Basic

/-! # Arithmetic monodromy of a twisted cameral arc -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.Endoscopy.Nonstandard

universe u v t

/-- The action on a chosen lift of an equivariant arc gives an action on the
root datum in the prescribed Weyl coset, extending geometric monodromy. -/
def ArithmeticMonodromyStatement : Prop :=
  ∀ {K : Type u} [Field K] (D : BasedDatum.{v,u,u})
    (a : toralInvariants K D.datum →ₐ[K] PowerSeries K)
    (x : toralAlgebra K D.X →ₐ[K] GeometricClosure K), IsCameralLift a x →
    ∀ h : HasFreeOrbit (LaurentSeries K) (toralAction K D.datum) x,
    (∀ y, IsCameralLift a y → ∃! w : D.datum.weylGroup, x.comp (toralAction K D.datum w) = y) →
    ∀ {Γ : Type t} [Group Γ] (N : Subgroup Γ) (iN : Inertia K ≃* N)
      (σ : Γ →* RingAut (GeometricClosure K)) (k : Γ →* RingAut K) (δ : Γ →* D.datum.Aut),
    (∀ i z, σ (iN i).val z = i z) → (∀ i, δ (iN i).val = 1) →
    (∀ γ, TameBaseCompatible (k γ).toRingHom (σ γ).toRingHom) →
    (∀ γ f, PowerSeries.map (k γ).toRingHom (a f) =
      a (invariantTransport K D.datum (δ γ)
        (@invariantScalarMap K K _ _ (k γ).toRingHom.toAlgebra _ _ _ _ _ D.datum f))) →
    let p := fun m => x (toralLinear K m)
    ∃! A : Γ →* D.datum.Aut,
      (∀ γ, A γ * (δ γ)⁻¹ ∈ D.datum.weylGroup ∧
        ∀ m, σ γ (p m) = p ((A γ).weightMap m)) ∧
      (∀ i, A (iN i).val = (cameralMonodromy D.datum x h i).val) ∧
      (∀ [TopologicalSpace Γ], IsLocallyConstant ⇑δ →
        (∀ m, IsLocallyConstant (fun γ => σ γ (p m))) → IsLocallyConstant ⇑A) ∧
      ∀ (w : D.datum.weylGroup) (γ : Γ) (B : D.datum.Aut),
        (B * (δ γ)⁻¹ ∈ D.datum.weylGroup ∧
          ∀ m, σ γ (p (w • m)) = p (w • B.weightMap m)) ↔ B = w.val⁻¹ * A γ * w.val

end Langlands.Ngo.Local
