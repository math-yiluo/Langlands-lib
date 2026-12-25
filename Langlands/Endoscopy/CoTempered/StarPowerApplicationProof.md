# Applying the induction on the restricted system

`starPowerApplication` proves `StarPowerApplicationStatement`. First
apply the normalization result (the second part of the assumed
normalization statement) with the orbital and matching identities to each
`OrderedNormalization.Data` supplied by `OrderedSwap.ChartData`: at the
original presentation and at the matched single-block presentation. This
gives the parabolic data `OrderedSwap.Parabolic` at both. Keeping the given duality, ordered rows, fibers, terminal comparisons and
matched inductions gives `OrderedSwap.Data`. Apply the ordered scalar
reduction with the assigned row coordinates, the chart comparison and the
single-summand diagrams.

It remains to produce the packet steps. Invoke the power step construction
and keep the supplied tower and branch models on each row. To obtain the
missing restrictions, apply the odd restriction theorem to the one-pair
laws in the family of the source. For separation, the pairing on every
tempered occurrence is injective by the in-range pairing bijection, since
membership in the restricted table gives the degree bound. Use the same
row coordinates and tempered labels throughout. This completes the power
model and hence the ordered reduction, whose conclusions are already on
the unrestricted system.
