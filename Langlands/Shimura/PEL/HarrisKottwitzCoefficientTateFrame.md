# The adelic frame and the local Tate action

Let \(v\) be a finite place of \(\mathbb Q\) over the prime \(p\). Prime
extraction sends the full rational Tate module to its \(p\)-component. In the
coordinates of an adelic frame \(\eta\) with rational model \(V\), this
extraction factors through evaluation at \(v\), giving the rational linear
map `localFrameToPrime` from \(\mathbb Q_v\otimes_{\mathbb Q}V\) to the
rational \(p\)-adic Tate module.

The prime-away splitting lifts each prime Tate vector to a full rational
Tate vector with zero away component. Applying the inverse frame to that
lift and evaluating the coordinates at \(v\) proves
`localFrameToPrime_surjective`. Together with `localFrameToPrime_injective`
this gives `localFrameToPrimeEquiv`.

For a Harris frame, suppose \(\gamma\) carries \(\eta\) to its translate
by \(u\) in the opposite finite adelic point group. The convention for the
left regular module makes this translation right multiplication by
\(u^{\mathrm{unop}}\) on full adelic coordinates.
`cmHarrisPrimeTateFrame_action` lifts a vector of local coordinates through
evaluation at \(v\), applies the translation formula, and projects to the
prime Tate module. Equivariance of prime extraction and multiplicativity
of evaluation give right multiplication by the local component of
\(u^{\mathrm{unop}}\).

Applying this formula to a vector multiplied on the right by the inverse
local unit yields `cmHarrisPrimeTateFrame_inv_action`. Its group element is
the evaluation of \((u^{\mathrm{unop}})^{-1}\). If \(u\) comes from an
opposite compact open level, `CompactOpenLevel.inverseOppositeEquiv_coe`
identifies that inverse with the underlying ordinary group element used
in the coefficient action.
