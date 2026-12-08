# The final weak class in Jacquet heads of a segment cosocle

For the Hilbert-pairing Steinberg family with `KPTensorFactorsFor`,
let \(\Delta=[a,b]_\rho\) be a cuspidal segment of base rank \(r_0\).
Write \(L(\Delta)_\omega\) for its cosocle and \([\rho\nu_\rho^b]\)
for the weak class of its last member.
The multiset of the weak classes of all members is its full weak cuspidal
support in the sense that every weak cuspidal support equals that multiset.
In every irreducible two-block Jacquet subquotient presented as a
metaplectic tensor product of irreducibles, the first factor has
\([\rho\nu_\rho^b]\) in every weak cuspidal support. Together these
properties give `KPJacquetHeadContains` for the last class.

For a segment socle with an irreducible quasicuspidal base and
`KPTensorFactorsFor`, any supplied weak cuspidal support equals the
member multiset, for either sign of the segment step. The proof uses
quasicuspidality of the inducing word and the equal-block formula
`IsKPWeakCuspidalSupport.eq_of_size_eq`. Applying it to the cosocle viewed as the
socle of the reversed segment and reindexing by `Fin.revPerm` gives the
full support formula for the cosocle.

The two-block calculation follows Kaplan, Lapid and Zou, Proposition 7.2,
by applying `KPSegment.split_jacquet_tensor` to the reversed segment.
When the base rank divides the first block size it also divides the
second size. For second size \(q r_0\), the first tensor factor is a cosocle
of \([a+q,b]_\rho\). Its final member has the same weak class as the final
member of \(\Delta\). Factor recovery identifies that factor up to weak
equivalence with the first factor of the given Jacquet subquotient. Weak
cuspidal support is invariant under weak equivalence. In the nondivisible
case the Jacquet module of the reversed segment socle is zero.

Kaplan, Lapid and Zou, *Classification of irreducible representations of
metaplectic covers of the general linear group over a non-archimedean local
field*, Represent. Theory 27 (2023), §5.4 and Proposition 7.2.
[doi:10.1090/ert/659](https://doi.org/10.1090/ert/659)
