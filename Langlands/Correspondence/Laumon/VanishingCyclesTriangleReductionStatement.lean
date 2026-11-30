import Langlands.Correspondence.Laumon.VanishingCycles

/-!
# The system of maps on the vanishing cycles from its part over `Ω_s`

`VanishingCyclesTriangleStatement` asks for the long exact sequence of the vanishing-cycles
triangle and for a compatible system of maps on the chosen vanishing cycles of a strict chart
(`VanishingCyclesMaps.IsSystem`). The generic-fibre comparisons `Φ(K) ⟶ Φ_a(K)` of such a system,
with their compatibilities, follow from the other maps and the comparison of the nearby cycles
formed with `Ω_s` and with `Ω_a` (`NearbyGenericFibreComparisonStatement`). This module states
the other part of the system as `VanishingCyclesMapsStatement` and the implication as
`VanishingCyclesTriangleReductionStatement`.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

/-- **Maps on the vanishing cycles over `Ω_s`**, a premise for the pro-étale setting with
condensed coefficients (motivated by the cone construction of SGA 7 XIII (1.4.2), pp. 97–98,
for equivariant complexes over a fixed coefficient ring): for every strict chart there are maps
on the chosen vanishing cycles, `VanishingCyclesMaps ι f`, whose maps of inputs are functorial
and compatible with the triangles (`VanishingCyclesMaps.IsFunctorial`), whose arithmetic action
is compatible with the triangles, satisfies the unit and composition laws and is natural
(`VanishingCyclesMaps.IsEquivariant`), and whose coefficient comparisons satisfy
`VanishingCyclesMaps.IsCoefficientCompatible`. These three properties do not involve the
generic-fibre comparisons `VanishingCyclesMaps.generic`. -/
def VanishingCyclesMapsStatement : Prop :=
  ∀ (k : Type u) [Field k] (A : Type u) [CommRing A] (ι : A →+* endStrictRing k)
    (X : Scheme.{u}) (f : X ⟶ Spec (.of A)),
    ∃ S : VanishingCyclesMaps ι f, S.IsFunctorial ∧ S.IsEquivariant ∧ S.IsCoefficientCompatible

/-- **The vanishing-cycles triangle and its system of maps from the part over `Ω_s`**:
`VanishingCyclesMapsStatement` and `NearbyGenericFibreComparisonStatement` imply
`VanishingCyclesTriangleStatement`, in the same universe `u`. -/
def VanishingCyclesTriangleReductionStatement : Prop :=
  VanishingCyclesMapsStatement.{u} → NearbyGenericFibreComparisonStatement.{u} →
    VanishingCyclesTriangleStatement.{u}

end Langlands.Henniart.Laumon
