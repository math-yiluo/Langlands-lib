import Langlands.Stabilization.Local.WeightedReal.KRealAssembly
import Langlands.Stabilization.Local.WeightedReal.KRealRegular

/-! # Extension from regular values on a family of semisimple classes -/

noncomputable section

open Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer KOrbital
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {ι : Type} {K : MW.KSpace} (C : KOrbital.Data K) (O : ι → Set K.points)

/-- Families of regular values admitting a measured test representative near
each member of `O`. Different members may use different tests. -/
def kLocalValues : Submodule ℂ ((Σ i, Regular (K.θ i)) → ℂ) :=
  ⨅ j, LinearMap.range (kRegularValues C) ⊔ kRegularNull C (O j)

/-- The geometric functional `F` is given on each summand by a test whose
regular values have the prescribed germ there. -/
def kRepresents (v : (Σ i, Regular (K.θ i)) → ℂ)
    (F : Module.Dual ℂ (kGeomFamily C O ⊗[ℂ] DualMes C)) : Prop :=
  ∀ j, ∃ f : KOrbital.I C ⊗[ℂ] Mes C,
    v - kRegularValues C f ∈ kRegularNull C (O j) ∧
      ∀ d, F (kGeomInclude C O j d) = kLocalPairing C (O j) d f

/-- The family contains the geometric semisimple class of each selected regular index, and
restriction to them detects the regular germs at every member. -/
def kRegularCover (R : Set (Σ i, Regular (K.θ i))) : Prop :=
  (∀ p ∈ R, ∃ j, O j = geometricSemisimpleClass K ⟨p.1, p.2.val⟩ ∧
    (⟨p.1, p.2.val⟩ : K.points) ∈ locus (O j)) ∧
  ∀ j (v : (Σ i, Regular (K.θ i)) → ℂ), (∀ p ∈ R, v p = 0) → v ∈ kRegularNull C (O j)

/-- The local extension and regular determination argument of MW V.1.3
and V.1.11 on the measured invariant quotient. Closed disjoint fibres
are used only for existence of the extension. -/
def KRealExtensionStatement : Prop :=
  ∀ (ι : Type) (K : MW.KSpace) (C : KOrbital.Data K) (O : ι → Set K.points),
    (∀ R, kRegularCover C O R →
      kRegularSpan C R ≤ kGeomFamily C O ∧
      ∀ (v w : (Σ i, Regular (K.θ i)) → ℂ)
        (F G : Module.Dual ℂ (kGeomFamily C O ⊗[ℂ] DualMes C)),
        kRepresents C O v F → kRepresents C O w G →
        (∀ d : kGeomFamily C O, d.val ∈ kRegularSpan C R →
          ∀ m : DualMes C, F (d ⊗ₜ[ℂ] m) = G (d ⊗ₜ[ℂ] m)) →
        F = G) ∧
    (kClosedFibres C O →
      ∃! E : kLocalValues C O →ₗ[ℂ] Module.Dual ℂ (kGeomFamily C O ⊗[ℂ] DualMes C),
        ∀ v, kRepresents C O v.val (E v))

end Langlands.Stabilization.Local.WeightedReal
