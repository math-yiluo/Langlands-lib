# Opposition on the Galois orbits of restricted roots

The comparison of Mœglin–Waldspurger I.6.3(13) needs one coordinate per
pair of opposite roots on passing to positive coordinates. The chart
already lists both orbits in each asymmetric pair, while the signed
coordinates for such an orbit include a formal copy for the negative
roots. The following derived construction specifies which orbits to use.

Reflecting an original root in itself negates its restriction. The
negative remains indivisible since reflecting any putative half root
in itself would give a half root of the initial restriction. The chart
therefore gives a unique orbit `opposite i` for the negative of the
representative of `i`. Translating gives the same conclusion at every
place of `i`. Applying this characterization twice proves involutivity,
and the fixed point condition is precisely `Symmetric`.

`Retained` uses a well-order on the orbit set. It keeps every fixed
point and the earlier orbit in each two-element pair. `retained_or`
and `symmetric_of_both` express coverage and the exact overlap.
