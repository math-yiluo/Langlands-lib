import Langlands.Endoscopy.GenericIntertwining.LeviChambers

/-! # Conjugation and the sets `P(M)` of parabolic decompositions with Levi factor `M`

For a family `std` of standard parabolic decompositions, the set
`parabolicsWithLevi std M` of decompositions `M ⋉ N_Q` conjugate to a standard one
behaves as expected under conjugation: each standard decomposition lies in the set
for its own Levi factor, a Weyl lift `x : Lift D E` carries `P(D.M)` onto `P(E.M)`,
and the pullback `x̃⁻¹ E x̃` of a standard decomposition `E` lies in `P(D.M)`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u w

/-- For a family `std` of standard parabolic decompositions of a nonarchimedean group `G`:
(1) every `std i = M_i ⋉ N_i` lies in `P(M_i)`;
(2) if a Weyl lift `x : Lift D E` carries `Q` (Levi `D.M`) onto `Q₁` (Levi `E.M`), that
is `x̃ Q x̃⁻¹ = Q₁` together with the unipotent radicals, then `Q ∈ P(D.M)` if and only if
`Q₁ ∈ P(E.M)`;
(3) for a Weyl lift `x : Lift D (std j)` into a standard decomposition, the pullback
`x̃⁻¹ (std j) x̃` lies in `P(D.M)`. -/
def ParabolicsWithLeviTransportStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G] {ι : Type w} (std : ι → Parabolic G),
    (∀ i : ι, (std i).toLevi ∈ parabolicsWithLevi std (std i).M) ∧
    (∀ {D E : Parabolic G} (x : Lift D E) (Q : LeviParabolic D.M) (Q₁ : LeviParabolic E.M),
      x.Transports Q Q₁ →
        (Q ∈ parabolicsWithLevi std D.M ↔ Q₁ ∈ parabolicsWithLevi std E.M)) ∧
    (∀ {D : Parabolic G} (j : ι) (x : Lift D (std j)),
      x.pullback ∈ parabolicsWithLevi std D.M)

end Langlands.Endoscopy.GenericIntertwining
