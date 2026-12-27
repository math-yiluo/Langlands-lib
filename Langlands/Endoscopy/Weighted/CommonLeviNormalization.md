# Descent and normalization with the preimage Levi

Given [comparison data for one twist](CommonLeviFactor.md), `LeviData.compare` gives the factor identity on the original weighted classes. It assumes that the group character restricts to the specified Levi character and that neutral conjugacy holds. The group coefficient includes the value of the character on the element moving the class to its chosen representative. The further weight uses the transporter whose inverse acts in the Lie representative.

The [moved source identity](LeviSourceFactor.md) is applied with the given refinement and an empty family of auxiliary rows, since this identity only uses the group coefficient. Restriction identifies the character on the transporter in the Levi. Then `compare_source` gives the result with the scalar at the initial pair, without requiring comparison data for any other twist.

`EqualLifts` records equality of the two extension values. Membership in the chosen normalized cosets suffices for this equality. When the relative constant is one, `one_iff` uses the scalar formula to show that equality of the extension values is necessary and sufficient for the full scalar to be one.

`Calibration` supplies a realization of the preimage pinning and an unramified reference with the same Weyl bundle. Under these hypotheses the [reference calculation](LeviFullReduction.md) gives relative constant one, so `Calibration.one` and `Calibration.normalized` follow under `EqualLifts`. This argument allows a ramified splitting field for the torus being compared. It does not construct the realization or prove coset membership for a particular diagram.
