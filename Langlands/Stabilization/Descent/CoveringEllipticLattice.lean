import Langlands.Stabilization.Descent.CoveringLeviIndex
import Mathlib.Algebra.Module.ZLattice.Covolume

/-! # Ellipticity and the character lattices in MW VII.4.5 -/

namespace Langlands.Stabilization.Descent

open Langlands.Endoscopy.LocalDuality MeasureTheory

universe u v w

/-- In character coordinates, the inclusion of the identity component of
`Z(Ĝ')^Γ` in `Z(Ĝ)`. The map `r` restricts characters from `Z(Ĝ')` to `Z(Ĝ)`. -/
def ellipticCentreInclusion {Γ : Type u} [Group Γ] {P Q : Type v}
    [AddCommGroup P] [AddCommGroup Q] (ρ : Representation ℤ Γ P) (r : P →ₗ[ℤ] Q) : Prop :=
  ∀ κ ∈ Subgroup.connectedComponentOfOne (fixedDual ρ),
    ∀ x ∈ LinearMap.ker r, κ.val (Multiplicative.ofAdd x) = 1

/-- The integral lattice calculation of MW VII.4.5, proof of (4), p. 809.
Here `P` and `Q` are the character modules of the endoscopic and ambient dual
centres. The last equality uses common real coordinates for the lattices. -/
def CoveringEllipticLatticeStatement : Prop :=
  ∀ {Γ : Type u} [Group Γ] {P Q : Type v} [AddCommGroup P] [AddCommGroup Q]
    [Module.Finite ℤ P] [Module.Finite ℤ Q]
    (ρ : Representation ℤ Γ P) (τ : Representation ℤ Γ Q)
    (r : P →ₗ[ℤ] Q) (hr : ∀ g x, r (ρ g x) = τ g (r x)),
    Function.Surjective r →
    let f := characterPullback ρ τ r hr
    (ellipticCentreInclusion ρ r ↔ Function.Bijective f) ∧
    (ellipticCentreInclusion ρ r →
      Function.Bijective f.dualMap ∧
      ∀ {E : Type w} [NormedAddCommGroup E] [MeasurableSpace E]
        (j : centreLattice τ →ₗ[ℤ] E) (μ : Measure E),
        LinearMap.range (j ∘ₗ f.dualMap) = LinearMap.range j ∧
        ZLattice.covolume (LinearMap.range (j ∘ₗ f.dualMap)) μ =
          ZLattice.covolume (LinearMap.range j) μ)

end Langlands.Stabilization.Descent
