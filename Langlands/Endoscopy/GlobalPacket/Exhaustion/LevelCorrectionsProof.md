# Proof of the common level formula

Use `eventually_all_finset` on the support of the family. At a simple
site apply `heckeLevels` to a bound for the representative, starting
above the initial set of places. This choice of threshold uses only the
test and the site. At any larger level, the representative becomes a
level test and retains its symmetry. For any parameter, the proper
system therefore supplies matching functions by `symmetric`.

The last equality of `AtParameter`, obtained from `AtParameters.simple`,
identifies the difference of the proper contributions with the correction
for the level test. It applies both to these matching functions and to
arbitrary witnesses of the row relation. Use equality of the underlying
Hecke tests to return to the original representative. At other sites use
`correction_product`. These equivalences give the forward implication by
finite sum congruence. Conversely, use the original site corrections as
witnesses of the row values.
