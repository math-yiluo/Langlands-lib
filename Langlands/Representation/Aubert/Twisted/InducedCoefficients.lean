import Langlands.Representation.Aubert.Twisted.InducedSupports

/-! # Exchanged coefficient summands for a parabolic meeting both components -/

noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency.types false
namespace Langlands.Aubert.Twisted.IndexTwo
open Langlands.Induction

universe g r s l
variable {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (K : OpenSubgroup G) (D : IndexTwo K.toSubgroup) (P : Subgroup G) (hε : D.ε ∈ P)
    {V : Type r} [AddCommGroup V] [Module ℂ V] {W : Type s} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ P V) (π : Representation ℂ (P.comap K.toSubgroup.subtype) W)

/-- The two summands of the restriction of the coefficient are exchanged by the
outside element of the parabolic. -/
structure CoefficientPair where
  inc : π.IntertwiningMap (openSubgroupInducingRepresentation P K σ)
  res : (openSubgroupInducingRepresentation P K σ).IntertwiningMap π
  retract : ∀ x, res (inc x) = x
  total : ∀ x, inc (res x) + σ ⟨D.ε,hε⟩ (inc (res (σ ⟨D.ε,hε⟩ x))) = x

namespace CoefficientPair
variable {K D P hε σ π} (C : CoefficientPair K D P hε σ π)

/-- Include the first coefficient in the restriction model, then return to the
ambient function on the full group by covariance. -/
def inclusion : Representation.IntertwiningMap (smoothInduced _ π)
    ((smoothInduced P σ).comp K.toSubgroup.subtype) :=
  (stableModel K D P σ hε).symm.toIntertwiningMap.comp (smoothInducedMap _ C.inc)

/-- Restrict the function and project its coefficient. -/
def projection : Representation.IntertwiningMap ((smoothInduced P σ).comp K.toSubgroup.subtype)
    (smoothInduced _ π) :=
  (smoothInducedMap _ C.res).comp (stableModel K D P σ hε).toIntertwiningMap

theorem inclusion_eval (f : SmoothFunctions _ π) (x : K) :
    eval _ _ (stableModel K D P σ hε (C.inclusion f)) x = C.inc (eval _ _ f x) := by
  change eval _ _ (stableModel K D P σ hε ((stableModel K D P σ hε).symm
    (smoothInducedMap _ C.inc f))) x = _
  rw [Representation.Equiv.apply_symm_apply]
  rfl

theorem projection_eval (f : SmoothFunctions P σ) (x : K) :
    eval _ _ (C.projection f) x = C.res (eval _ _ (stableModel K D P σ hε f) x) := rfl

theorem retract_induced (f : SmoothFunctions _ π) : C.projection (C.inclusion f) = f := by
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change eval _ _ (C.projection (C.inclusion f)) x = eval _ _ f x
  rw [C.projection_eval, C.inclusion_eval, C.retract]

theorem total_induced (f : SmoothFunctions P σ) :
    C.inclusion (C.projection f) + smoothInduced P σ D.ε
      (C.inclusion (C.projection (smoothInduced P σ D.ε f))) = f := by
  apply (stableModel K D P σ hε).injective
  rw [map_add]
  apply Subtype.ext
  apply Subtype.ext
  funext x
  change eval _ _ (stableModel K D P σ hε (C.inclusion (C.projection f))) x +
    eval _ _ (stableModel K D P σ hε (smoothInduced P σ D.ε
      (C.inclusion (C.projection (smoothInduced P σ D.ε f))))) x =
    eval _ _ (stableModel K D P σ hε f) x
  rw [C.inclusion_eval, C.projection_eval, stableModel_epsilon, C.inclusion_eval,
    C.projection_eval, stableModel_epsilon, D.conjugation_conjugation, C.total]

/-- The model on the first coefficient suffices for full equivariance, even
though the parabolic meets both components. -/
def induced : D.SupportModel (smoothInduced P σ) (smoothInduced _ π) where
  inc := C.inclusion
  res := C.projection
  retract := C.retract_induced
  proj := {
    p := (C.inclusion.comp C.projection).toLinearMap
    comm h x := Representation.IntertwiningMap.isIntertwining _ _ (C.inclusion.comp C.projection) h x
    idem x := congrArg C.inclusion (C.retract_induced (C.projection x))
    total := C.total_induced }
  composite _ := rfl

end CoefficientPair

section Levi
variable {L : Type l} [Group L] {H : Subgroup L} {E : IndexTwo H}
    (j : P →* L) (hj : ∀ p : P.comap K.toSubgroup.subtype,
      j (K.toSubgroup.subtype.subgroupComap P p) ∈ H)

/-- Projection on the connected parabolic in the coordinates of the Levi. -/
def connectedProjection : P.comap K.toSubgroup.subtype →* H :=
  (j.comp (K.toSubgroup.subtype.subgroupComap P)).codRestrict H hj

variable {ρ : Representation ℂ L V} {τ : Representation ℂ H W} (M : E.SupportModel ρ τ)
    (χ : P →* ℂˣ)

/-- Inflation and the normalization character preserve a pair of exchanged
coefficients. The character of the outside involution squares to one. -/
def leviPair (hjε : j ⟨D.ε,hε⟩ = E.ε) : CoefficientPair K D P hε
    (twist χ (ρ.comp j)) (twist (χ.comp (K.toSubgroup.subtype.subgroupComap P))
      (τ.comp (connectedProjection K P j hj))) where
  inc := twistIntertwining (χ.comp (K.toSubgroup.subtype.subgroupComap P))
    (restrictAlongMap (connectedProjection K P j hj) M.inc)
  res := twistIntertwining (χ.comp (K.toSubgroup.subtype.subgroupComap P))
    (restrictAlongMap (connectedProjection K P j hj) M.res)
  retract := M.retract
  total x := by
    let p : P := ⟨D.ε,hε⟩
    have hp : p * p = 1 := Subtype.ext D.mul_self
    have hχ : (χ p : ℂ) * (χ p : ℂ) = 1 := by
      rw [← Units.val_mul, ← map_mul, hp, map_one, Units.val_one]
    change M.inc (M.res x) + (χ p : ℂ) • ρ (j p)
      (M.inc (M.res ((χ p : ℂ) • ρ (j p) x))) = x
    have he : j p = E.ε := hjε
    rw [he, map_smul, map_smul, map_smul, smul_smul, hχ, one_smul,
      M.composite, M.composite, M.proj.total]

end Levi
end Langlands.Aubert.Twisted.IndexTwo
