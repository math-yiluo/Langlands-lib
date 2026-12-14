# A common fixed-centre spectrum for varying regular places

The uniqueness conclusion in Flicker and Kazhdan, *Metaplectic correspondence* (1986), §28, concerns competitors that agree almost everywhere and are elliptic at two specified places. The exceptional set can depend on the competitor. The following construction works with all such competitors simultaneously in one prescribed central character.

## Choice of models

`KPTraceCoverData.IsNearSpectrum` asks for a pairwise orthogonal family of genuine discrete subspaces with the central action, both elliptic conditions and an almost-everywhere finite-place lift to the prescribed cuspidal realization. The closure of its span must contain every such subspace. `IsNearModel` records the local representations indexed by this family with a source index `none`. The source is a fixed-centre target for an ordinary component. The other indices carry local isotypic models in the central sector, retaining square-integrable ordinary witnesses at the auxiliary places and ordinary component witnesses at the other places where they lift.

`exists_nearSpectrum` assumes a finite measure, local splittings, irreducible metic components and existence of local fixed-centre targets. It applies the orthogonal family construction to the full competitor condition. Unitary transport preserves the central action and each local isotypy witness, and consequently preserves the cofinite condition. At the source use the local targets on the given metic witnesses. For the other indices `exists_fixedCentreComponent` supplies local models using ellipticity, the lift condition or the general discrete component result as appropriate. These choices precede any choice of free set.

## Conditional global conclusion

`globalLift_of_nearSpectrum` assumes the family, the models and `HasKPMovingRegularComparison` for them. The last assumption concerns regular product identities for each finite free set disjoint from the two auxiliary places, with an additional regular place and tests detecting missed competitors. The local models are admissible and irreducible. `globalLift_iff_target_equiv` turns equivalence with the source into the desired local lift. The moving-place argument therefore leaves exactly one index and proves the finite-place lift everywhere. By `IsKPDiscreteFamily.eq_of_single` every competing discrete subspace in the closed span equals the chosen one. This includes competitors outside the original family.

This implication still requires the regular trace identities. It neither supplies those identities nor proves existence of local targets from the metic condition alone.
