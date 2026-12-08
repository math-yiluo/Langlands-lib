# Squared radial coordinates for the invariant ball measure

`HarrisBallRadialOrthantStatement` gives the pushforward of `ballMeasure r` under the map with coordinates \( |z_i|^2/(1-\sum_j |z_j|^2) \). It is \(\pi^r\) times `positiveOrthantMeasure r`.

The proof of `harrisBallRadialOrthant` computes the distribution of the squared modulus of a complex coordinate from the volume of a disk. Taking the product and restricting to the ball yields Lebesgue measure on the open simplex with scalar \(\pi^r\). The fractional change of variables then cancels the invariant density by its Jacobian.
