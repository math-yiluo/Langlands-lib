# Connectedness of the Harris norm-one realization

The rank hypothesis makes the multiplier positive. On the norm-one slice its
square is \(1\), so positivity forces the multiplier to be \(1\). This
identifies the slice with the connected multiplier kernel.

The hull of the restricted realization is the character-square locus in the
similitude hull. Each point of that locus is the image of a similitude by
`harrisSimilitudeConnectedRealPoints`. The character-square equations put that
similitude in the zero group by `splitComponentProduct`. Thus the map from the
original zero group to the restricted hull is continuous and surjective. The
hull is connected, and a polynomial vanishing on its identity component
vanishes throughout the hull.

The last equality is `zeroGroup_zeroReductive`, the idempotence of restriction
to the zero group.
