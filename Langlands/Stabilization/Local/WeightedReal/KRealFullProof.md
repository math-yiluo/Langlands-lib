# Proof of the full-Levi invariant pairing on a real K-space

`kRealFull` establishes `KRealFullStatement`. The specialization of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1 (2016), V.1.3, pp. 474–475 to the full Levi uses the ordinary
test itself at every semisimple class. The K-space convention is the
one of V.1.10, p. 489. The regular determination argument implements
V.1.11, pp. 489–490, with this global representative on the invariant side.

## Classes and local representatives

The composition law for the frame maps makes each diagonal map an
idempotent equivalence, hence the identity. The composition law for
the shifts then forces the diagonal shift to be one. This proves
self-conjugacy. Every strongly regular point is semisimple and belongs
to the fibre over its own stable class, with unipotent factor one.
Since the regular set of indices here is the whole index type, vanishing
there implies vanishing in every germ. This proves `all_regular_cover`.

The restriction of `kFullInvariant` to any class is `kLocalPairing` by
linearity and the formula on pure tensors. Taking the original test as
the local representative gives `full_represents` without any disjointness
assumption on the indexed classes.

## The normalized generator test

The normalized dual coordinate takes the value one on the chosen Haar
vector. Thus at a regular generator the measured pairing with this dual
coordinate reads precisely the regular value of the given test. Conversely,
every dual measure is a scalar multiple of this coordinate by `dualCoord`.
Induction on the regular span extends agreement at these generators to
agreement on all regular combinations with all dual measures. The
uniqueness clause of `kRealExtension` now gives equality of the functionals.

## The component formula

`kRealRegular` realizes the evaluation in a component as a continuous
functional. Its membership in the regular span places it in `kFullGeom`.
On a projected tuple the evaluation is definitionally the component
source integral. By `realFullRegular` the normalized component integral
is both weighted limits of II.1.2(2), p. 186 and II.1.5(1), p. 194 with
the same pulled-back neutral Haar measure. Applying `pairing_tmul` gives
the common scalar factor \(m(n)\) for an arbitrary dual measure \(m\)
and measure \(n\).
