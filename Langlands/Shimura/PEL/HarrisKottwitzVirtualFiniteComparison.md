# Local matching from a finite Dieudonné realization

For a virtual reference $Z$ and a finite Dieudonné realization with its
compatibilities $d$, `AlternatingAtP` says that the pairing on the dual
rational Witt space obtained using the Weil tower is alternating. It uses
the realization `d.data` throughout.

`exists_atP_change_of_finite` derives a rational change matching the local
class at $p$ under this alternation hypothesis, division, regularity, norm
matching and the specified valuation of the multiplier. It is an internal
combination of three comparison results. `initial` uses the regular
bimodule of the reference to give an invertible comparison compatible with
the action and period. `nonempty_frame` uses the finite realization's
period lattice identity to obtain a comparison respecting a single step of
Frobenius. Its injectivity, spanning property and Frobenius equation supply
the frame required by `exists_atP_change`, which performs the polarization
comparison and the rational change.
