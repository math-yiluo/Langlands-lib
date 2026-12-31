# Local products on each realized occurrence

The theorem `sliceProducts` proves `SliceProductsStatement`. It uses the
separated presentation supplied by `SliceFactorsStatement` for each generator.
The uniform measure datum is the given family of local Haar measures. For
each occurrence, `Realizes` supplies the adelic pullbacks, the restricted
product, the packet action and the common image bound for that action.

Apply `OnSlice` to the presentation. Its integration identities give the
local operators. Their ranges at the displayed places lie in the prescribed
finite-dimensional spaces. At the remaining places the operators project
onto the unit line or vanish according to membership in the unramified set.
The infinite trace is the table entry in `OnSlice`. At each displayed finite
place the test in `sliceFactors` reduces to the fixed finite test, so taking
the operator trace gives the prescribed finite value.
