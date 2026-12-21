import Langlands.Endoscopy.GenericIntertwining.RootFactorProduct

/-! # Additivity and conjugation invariance of products of rank-one factors

Products of rank-one factors over separating root hyperplanes (`rootFactorProduct`) are
multiplicative along triples on which the chamber distance is additive, and are invariant
under conjugation by a Weyl lift when the rank-one factors are.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Aubert.General

universe u w

/-- For a family `std` of standard parabolic decompositions of `G`:
(1) if `M` has finitely many root Levi subgroups, then for any rank-one factors `f` the
scalars `r Q Q' = rootFactorProduct std M f Q Q'` satisfy `r_{Q''|Q} = r_{Q''|Q'} r_{Q'|Q}`
whenever `chamberDistance std M Q Q'' = chamberDistance std M Q Q' +
chamberDistance std M Q' Q''` (`ScalarAdditiveOn`, on any set `S`);
(2) if a Weyl lift `x : Lift D E` carries `Q, Q'` (Levi `D.M`) onto `Q₁, Q₁'` (Levi `E.M`),
and the rank-one factors `f` for `D.M` and `f'` for `E.M` satisfy
`f' (x̃ L x̃⁻¹) (x̃ (Q.P ∩ L) x̃⁻¹) (x̃ (Q'.P ∩ L) x̃⁻¹) = f L (Q.P ∩ L) (Q'.P ∩ L)` for every
root Levi `L` separating `Q` and `Q'`, then
`rootFactorProduct std E.M f' Q₁ Q₁' = rootFactorProduct std D.M f Q Q'`. -/
def RootFactorProductStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] {ι : Type w} (std : ι → Parabolic G),
    (∀ (M : Subgroup G) (f : Subgroup G → Subgroup G → Subgroup G → ℂ)
      (S : Set (LeviParabolic M)),
      {L : Subgroup G | IsRootLevi std M L}.Finite →
      ScalarAdditiveOn S (chamberDistance std M) (rootFactorProduct std M f)) ∧
    (∀ {D E : Parabolic G} (x : Lift D E) (f f' : Subgroup G → Subgroup G → Subgroup G → ℂ)
      (Q Q' : LeviParabolic D.M) (Q₁ Q₁' : LeviParabolic E.M),
      x.Transports Q Q₁ → x.Transports Q' Q₁' →
      (∀ L ∈ separatingLevis std D.M Q Q',
        f' (conjugateSubgroup x.rep L) (conjugateSubgroup x.rep (Q.P ⊓ L))
          (conjugateSubgroup x.rep (Q'.P ⊓ L)) = f L (Q.P ⊓ L) (Q'.P ⊓ L)) →
      rootFactorProduct std E.M f' Q₁ Q₁' = rootFactorProduct std D.M f Q Q')

end Langlands.Endoscopy.GenericIntertwining
