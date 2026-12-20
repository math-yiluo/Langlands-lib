import Langlands.Endoscopy.Weighted.NonstandardCentralizers

/-! # Fixed centres and real spaces in common Levi coordinates -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard

universe u
variable {D : BasedDatum.{0,0,0}} {Γ : Type} [Group Γ]

/-- Torus coordinates for a standard Levi `M` in `H`. The pinning of `H` is
chosen relative to `M`. The integral span identifies the Levi coroot lattice. -/
structure TorusLeviChart (M H : TorusPlacedDual D Γ) where
  u : H.datum.Y ≃+ M.datum.Y
  common : ∀ y, u (H.placement.characters y) = M.placement.characters y
  equivariant : ∀ γ y, u ((H.action γ).val.coweightEquiv.symm y) =
    (M.action γ).val.coweightEquiv.symm (u y)
  simple : Set H.datum.I
  subset : simple ⊆ H.datum.simple
  stable : ∀ γ j, j ∈ simple ↔ (H.action γ).val.indexEquiv j ∈ simple
  coroots : AddSubgroup.closure (Set.range M.datum.datum.coroot) =
    AddSubgroup.closure (u '' (H.datum.datum.coroot '' simple))

/-- Equations of the fixed ambient centre on the fixed Levi centre, both on
complex points and on real directions, allowing a nontrivial torus embedding. -/
def TorusLeviChartStatement (D : BasedDatum.{0,0,0}) (Γ : Type) [Group Γ] [Finite Γ]
    (E : Type u) [AddCommGroup E] [Module ℝ E] : Prop :=
  ∀ M H : TorusPlacedDual D Γ, ∀ c : TorusLeviChart M H,
    IsLeviCenterPair D M.fixed H.fixed ∧
    (∀ Φ : Set D.Y, H.placement.characters '' Φ = Set.range H.datum.datum.coroot →
      H.fixed = M.fixed ⊓ latticeAnnihilator (AddSubgroup.closure Φ)) ∧
    ∀ (h : E →ₗ[ℝ] DualDirections D) (r : E →ₗ[ℝ] DualDirections M.datum)
      (R : Submodule ℝ E), R.map h = torusDirections D M.fixed →
      (∀ x ∈ R, (r x).comp M.placement.characters = h x) →
        R.map r = torusDirections M.datum (LocalDuality.pinnedFixedCentre M.datum M.action) ∧
        (cutByCoroots M.datum r R (c.u '' Set.range H.datum.datum.coroot)).map h =
          torusDirections D H.fixed

end Langlands.Endoscopy.Weighted
