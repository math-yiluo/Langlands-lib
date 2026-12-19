# Neutral volumes of paired tori

The factor in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollary 8.2.10, is the volume of the integral points of the identity component of the finite type Néron model. Here we use `BoundedTorusModel`, which specifies the bounded group on unramified points and its relative identity component, as in §§3.8–3.9. We compare this factor for two tori with the compatible Haar measures of §1.12.

`neutralPowerComparison` extends maps in both directions to the neutral models. Functoriality on bounded points gives the extensions, and the prime-to-residue-characteristic assumption makes the common power invertible in the residue field.

`PairedHaar.neutral_volume_eq` uses `torusRealization` to choose a common denominator $n$ for the two inverse rational character maps. The resulting torus maps compose in either order to the $n^2$ power. The representative independence in `torusHaar` makes the chosen forward map compatible with the measures. The neutral models have connected special fibres, so `volume_eq_of_powerComparison` gives equality of the two volumes. This argument allows ramified tori.

`CameralHaar.neutral_volume_eq` specializes the result to regular paired characteristic parameters. The simultaneous chart in the definition of `CameralHaar` gives compatible tori by `cameralCharacters`, and the field point identifies the residue characteristic with the characteristic of the ground field. This proves equality of the volume factors alone.

Conversely, `pairedHaar_iff_neutral_volume_eq` recovers matching from equality of these volumes when both measures are Haar. Use `torusHaar` to construct a matched partner of the first measure. The forward implication identifies its volume on the compact open neutral subgroup with that of the given second measure, hence Haar uniqueness identifies the measures. `cameralHaar_iff_neutral_volume_eq` uses a simultaneous chart supplied by `cameralCharacters` to obtain this equivalence for the cameral relation. In particular the volume test does not require injectivity of an isogeny on the whole neutral subgroup.
