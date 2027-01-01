import Langlands.Stabilization.Ordinary.Local.CompoundGermDescent
import Langlands.Stabilization.Ordinary.Local.KOrbitalProduct

/-! # Comparison on products of orbital germs and measured real Levi distributions -/

noncomputable section
open Filter Topology Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital Weighted.OrbitalGerm
open Langlands.Stabilization.Local.WeightedReal
open scoped TensorProduct

set_option autoImplicit false

universe u v w s z

namespace Langlands.Stabilization.Ordinary.Local

/-- A common regular orbital evaluation with the coordinate on the Haar line. -/
def kMeasuredRegular {K : MW.KSpace} {L : MW.KLeviSpace K} {B : ∀ i, L.Cover i}
    (R : L.InducedSpace B) (C : KOrbital.Data R.toKSpace)
    (y : kEquiGeom R C ⊗[ℂ] DualMes C) : Prop :=
  ∃ p ∈ kCommonRegular R, ∃ δ : kEquiGeom R C,
    δ.val.toLinearMap = (invariant C).tests.eval p ∧ y = δ ⊗ₜ[ℂ] (coord C).toLinearMap

/-- The same finite expression represents the nearby values and the values on
all inputs mapping to distributions supported at the specified centres. -/
def splitGermValues {W : Type w} [Fintype W] {A : W → Tests.{u,v}} {D : W → Type z}
    [∀ w, AddCommGroup (D w)] [∀ w, Module ℂ (D w)] (e : ∀ w, D w →ₗ[ℂ] Dist (A w))
    (N : ∀ w, Filter (A w).Index) (r : (∀ w, (A w).Index) → ℂ) (h : (∀ w, D w) → ℂ) : Prop :=
  ∃ (n : ℕ) (d : Fin n → ℂ) (f : Fin n → ∀ w, (A w).Q),
    let P := compoundEvaluation (A := A) d f
    (∀ᶠ i in Filter.pi N, r i = P (fun w => (A w).eval (i w))) ∧
    (∀ δ, (∀ w, e w (δ w) ∈ geometricAt (A w) (N w)) → h δ = P (fun w => e w (δ w)))

/-- A mixed compound form vanishes on the entire product if its regular
values vanish as germs on the detecting sets. If the finite-place maps
cover every germ space, the conclusion also recovers the unrestricted germs. -/
def MixedGermPassageStatement : Prop :=
  ∀ (W : Type w) [Fintype W] (A : W → Tests.{u,v}) (J : W → Type s)
    (N : ∀ w, J w → Filter (A w).Index) (U : ∀ w, J w → Set (A w).Index)
    (D : W → Type z) [∀ w, AddCommGroup (D w)] [∀ w, Module ℂ (D w)]
    (e : ∀ w, D w →ₗ[ℂ] Dist (A w)),
    (∀ w j, Detects (A w) (N w j) (U w j)) →
    (∀ w, (⨆ j, (geometricAt (A w) (N w j)).comap (e w)) = ⊤) →
    ∀ (V : Type) [Finite V] [DecidableEq V] (K : V → MW.KSpace)
      (L : ∀ v, MW.KLeviSpace (K v)) (B : ∀ v i, (L v).Cover i)
      (R : ∀ v, (L v).InducedSpace (B v)) (C : ∀ v, KOrbital.Data (R v).toKSpace),
      (∀ v, ∀ i : (L v).support, FiniteGeometricOuterOrder ((K v).θ i.val)) →
      (∀ v, kEquiCharts (R v) (C v)) →
      let E := fun v => ↥(kEquiGeom (R v) (C v)) ⊗[ℂ] DualMes (C v)
      let reg := fun y : ∀ v, E v => ∀ v, kMeasuredRegular (R v) (C v) (y v)
      ∀ (H : MultilinearMap ℂ D (MultilinearMap ℂ E ℂ))
        (r : (∀ v, E v) → (∀ w, (A w).Index) → ℂ),
        (∀ (c : ∀ w, J w) δ, (∀ w, e w (δ w) ∈ geometricAt (A w) (N w (c w))) →
          ∀ x v, kEquiLocal (R v) (C v) ((H δ).toLinearMap x v)) →
        (∀ y, reg y → ∀ c : ∀ w, J w, splitGermValues (A := A) e (fun w => N w (c w))
          (r y) (fun δ => H δ y)) →
        ((∀ y, reg y → ∀ c : ∀ w, J w, ∀ᶠ i in Filter.pi (fun w => N w (c w)),
          (∀ w, i w ∈ U w (c w)) → r y i = 0) → H = 0) ∧
        ((∀ w j, geometricAt (A w) (N w j) ≤ LinearMap.range (e w)) → H = 0 →
          ∀ y, reg y → ∀ c : ∀ w, J w, ∀ᶠ i in Filter.pi (fun w => N w (c w)), r y i = 0)

end Langlands.Stabilization.Ordinary.Local
