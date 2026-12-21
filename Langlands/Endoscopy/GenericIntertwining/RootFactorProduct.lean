import Langlands.Endoscopy.GenericIntertwining.LeviChambers

/-! # Normalizing scalars as products of rank-one factors over separating root hyperplanes

For `Q, Q'` in `P(M)` the root Levi subgroups `L ⊋ M` (minimal Levi subgroups containing
`M` properly, one for each root hyperplane of `a_M`) that separate `Q` from `Q'` are those
with `Q ∩ L ≠ Q' ∩ L`; their number is `chamberDistance`. Given rank-one factors
`f L H H'` (the factor `r^L_{H'|H}` for the parabolics `H, H'` of `L` with Levi factor `M`),
`rootFactorProduct` is the product of `f L (Q ∩ L) (Q' ∩ L)` over the separating `L`. This
is the shape of Arthur's normalizing factor `r_{Q'|Q}(φ_λ)` of (2.3.3): the representation
`ρ_{Q'|Q}` of `ᴸM` on `n̂_{Q'} / (n̂_{Q'} ∩ n̂_Q)` is the direct sum over the separating root
hyperplanes of the representations `ρ^L_{Q'∩L|Q∩L}`, and `L`-functions and `δ`-factors are
multiplicative in direct sums.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u w

variable {G : Type u} [Group G] [TopologicalSpace G] {ι : Type w}

/-- The root Levi subgroups `L ⊇ M` with `Q.P ∩ L ≠ Q'.P ∩ L`: the root hyperplanes of
`a_M` separating the chambers of `Q` and `Q'`. Its cardinality is
`chamberDistance std M Q Q'`. -/
def separatingLevis (std : ι → Parabolic G) (M : Subgroup G) (Q Q' : LeviParabolic M) :
    Set (Subgroup G) :=
  {L | IsRootLevi std M L ∧ Q.P ⊓ L ≠ Q'.P ⊓ L}

/-- The product, over the root Levi subgroups `L` separating `Q` and `Q'`, of the rank-one
factors `f L (Q.P ∩ L) (Q'.P ∩ L)`. With `f L H H' = r^L_{H'|H}` this is the scalar
`r_{Q'|Q}`; the product is a `finprod`, equal to `1` if the separating set is infinite. -/
def rootFactorProduct (std : ι → Parabolic G) (M : Subgroup G)
    (f : Subgroup G → Subgroup G → Subgroup G → ℂ) (Q Q' : LeviParabolic M) : ℂ :=
  ∏ᶠ L ∈ separatingLevis std M Q Q', f L (Q.P ⊓ L) (Q'.P ⊓ L)

end Langlands.Endoscopy.GenericIntertwining
