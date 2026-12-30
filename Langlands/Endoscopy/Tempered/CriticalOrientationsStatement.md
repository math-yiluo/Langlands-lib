# Both orientations of the paired test

`CriticalOrientationsStatement` specializes the paired test to the
simple sites of a single adelic spectral expansion. Its origin is the
coupled comparison for a repeated constituent in Arthur §6.4,
pp. 330–332, and Mok §7.4, pp. 201–204. The passage from the adelic
diagram to the hypotheses of `CriticalPairingStatement` is an internal
calculation.

Fix a spectral expansion \(Y\), simple sites with spectra, and the inputs
of the ordinary diagram. Use their family \(J\), the prescribed linear
parameter \(\varphi\), the parity data and a `Cover` at \(j\). The plane
site \(e\) and companion site \(v\) have distinct indices. One is \(j\)
and the other has the same character. Assume `double`, the predicate
used by `predict` to allow the whole cover. In the paired branches this
means every constituent has multiplicity two.

The ambient model has order two. In the unitary case give product
coordinates in which the ambient twist is the exchange composed with
`UnitaryExtension.theta` on both factors. Require each datum element
to have square centralizing the ambient dual. In the other case give
the two inclusions of dual centres and the two `InnerLifts` conditions.
Here the inclusions concern the whole dual centre, before taking
fixed points.

Give the two `atExpansion` regroupings on the extension by zero of
the same prediction on the cover. The other inputs are the two block
models, plane spectrum and relative labels, the rank-one block and
connectedness at the companion, inducing data at the plane, and the
companion action, decomposition and product formulas. Require finite
range and the stated place factorizations on the expansion with
`Cover.covers` at the radius of \(\varphi\).

The result is `CriticalTrace.Pair` on `Criteria.chosen` for the tests
`onSupport` with `predict J U₀ j double M`. It keeps \(e\) as the
plane even when \(j=v\). The statement assumes the two sites and their
local and spectral inputs. It does not assert that every row has
these realizations.
