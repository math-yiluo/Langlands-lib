# Character moments from an auxiliary supercuspidal factor

`HasCharacterMoments` records a quotient trace moment expansion on some
Hilbert space with coefficients given by scalar multiples of local
irreducible admissible distribution characters. The Hilbert space and the
index set may differ on the two sides. This is the information needed from
spectral decomposition to apply a local character identity to the moments.

For a family `IsPowerSectionFamily` the finite place supplying
supercuspidality is distinct from the varying place. It suffices to check
its input at the base index and power index zero. Both proofs use the
stationary finite factors, the common level and the finite translation
formula for sections. The global tests are the normalized split tensors,
with a fixed split Haar measure and scalar.

* `linearMoments` uses the linear supercuspidal test to give vanishing
  constant terms for all two-sided slices. Smoothness of the prescribed
  complex powers and local constancy of the finite tests imply adelic test
  regularity. The linear section moment theorem then applies on the
  canonical cuspidal space with the transported norm-one Haar measure.
* `coverProduct` uses a supercuspidal form in twisted local coordinates.
  Each complex power at index $2i+1$ has a convolution presentation.
  Combining these presentations with the finite factors gives a global
  convolution up to scalar with vanishing radical integrals in its right
  factor.
* `coverMoments` uses this product to obtain the split quotient trace with
  uniform normalization. The local embedding is continuous by the twisted
  coordinate homeomorphism. The local model on each irreducible summand,
  the smooth slices and the scaled power law thus give the cover character
  moments for the specified quotient Haar measure.
