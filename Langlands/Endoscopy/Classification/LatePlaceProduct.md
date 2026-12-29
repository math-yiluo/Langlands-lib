# Splitting one place on a discrete automorphic copy

`LatePlaceProductStatement` specializes the splitting of the integrated
action in `IsotypicTrace.compression_split_eq` to one irreducible copy
chosen by `HeckeDiscrete`. This is an operator step in the spectral
expansion on product tests in Arthur §7.4 and Mok §8.4.

Fix a finite place, an identification of the open identity subgroup
with its place group and an adelic function \(w\) invariant under right
translation by that place group. There is a single bounded operator
\(Y\) on the copy commuting with the local action. For each identity
test \(f\) and Hecke test \(t\) whose value is the product of the
transported local restriction of \(f\) and \(w\), the compressed
operator is \(A_f Y\). Here \(A_f\) integrates the local action against
`inside f` with the Haar measure inherited from the full local group.

The quantifiers keep \(Y\) fixed as \(f\) varies. This lets the trace
identity in `LocalGroup.CopyFactor.FactorsTrace` use a common scalar
for the whole family. The assertion imposes no trace class condition
and makes no integrability assertion about an arbitrary \(w\).
