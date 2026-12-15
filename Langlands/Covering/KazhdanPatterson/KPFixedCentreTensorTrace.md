# Traces of restricted tensors after the central cutoff

`kpTensorCentralAverages` forms the family of local central averages from
the respective measures, characters and factors. This family enters both
trace formulas.

`RestrictedProductCocycleData.exists_kpTensorTraceScale` for the cover and
`kpTraceCentreCoordinates.exists_kpLinearTensorTraceScale` for the ordinary
group choose Haar measures on the local centres and a nonzero scalar $d$.
Fix the splitting, reference central test, integration measures and continuous
open coordinate homomorphism $\beta$ with finite kernel. For all representations
with the prescribed central character, if the integral in these coordinates
has trace class and trace $a$, then `HasKPTraceValue` holds with trace $da$
for the local central averages. The tensor must vanish off the image of
$\beta$. The ordinary factors are eventually level indicators. The cover
factors have compatible genuineness and their supports eventually project
into the levels. Each theorem chooses its own scalar.

These are consequences of the normalized tensor identities in
`KPTraceNormalizedTensor` and the change of measures in
`exists_kpNormalizedTraceScale`. In each case the normalized global average
is a finite product over the restricted tuple, and the local averages are
eventually one at the identity. To extend this equality to the entire level,
compare the central integrands there with the integrands at the identity.
On the cover `kpTrace_tensor_tail` computes both as the same indicator.
On the ordinary side, right multiplication by a member of the level preserves
membership. `HasKPTestProduct.of_finprod` then discards every factor outside
a sufficiently large finite set when the corresponding entries belong to
the levels. This gives the uniform finite product required for the cutoff
trace computation.
