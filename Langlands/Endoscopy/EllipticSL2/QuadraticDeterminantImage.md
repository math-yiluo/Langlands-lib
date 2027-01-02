# The joint elliptic image for adelic SL₂

Fix a number field \(K\), quadratic presentations \(p\), a trace index
\(T\), an adelic group volume and orbital data \(M\) as in
`Langlands.Stabilization.Elliptic.SL2.Orbital`. All regular evaluations
below are on the diagonal rational points. The group test to be found
is a continuous compactly supported complex function on adelic SL₂.

## Two independent trace tables

For an adelic class \(a\) at a nonsplit trace \(t\), `traceSign` is
\(+1\) if \(a\) is in the image of localization from the rational
classes, and \(-1\) otherwise. `weight_fibre` identifies this with the
determinant sign at any regular torus point above \(t\). The proof uses
`sign_adelic_eq` and transports membership in the localization image
by `mem_range_localize_cast`. In particular `total_true` expresses the
signed total as a function `signed` of the trace alone.

`traceSign_both` chooses a point above the trace using `TraceIndex.above`.
Pull the identity label and a label provided by
`SL2.exists_sign_eq_neg_one` back along the determinant equivalence
`fibre`. They give adelic classes of opposite signs.

`exists_pair_iff` proves that a stable table \(s\) and a signed table
\(y\) on the nonsplit traces occur together exactly when each has finite
support. Necessity follows by projecting the support in
`OrbitalData.value_support_finite` to traces. For sufficiency choose
classes \(a_t,b_t\) of signs \(+1,-1\) at each trace and prescribe

\[
 O_{a_t}=\frac{s(t)+y(t)}2,\qquad
 O_{b_t}=\frac{s(t)-y(t)}2.
\]

Set all other orbital integrals to zero. The two classes are distinct,
so adding and subtracting gives the desired sums. The support lies in
the union of the images of
\(\operatorname{supp}(s)\cup\operatorname{supp}(y)\) under the two
class selections. Apply `AdelicOrbit.exists_test` to this finite table
with the given orbital measures.

## Prescribing the identity and torus data

For a torus family \(h\), `restriction` records its values on the
disjoint union `TorusPoints p` of all regular rational points.
`Invariant` means that the values at \(z\) and \(z^{-1}\) agree on each
torus. `invariant_iff` uses `TraceIndex.fibre` to identify this condition
with constancy on each trace fibre. By `matchesTori_iff_signed`,
matching means precisely that the restriction is the pullback along
`T.tr` of the signed table.

`exists_matchesTori_iff` therefore gives the following joint criterion
for the stable table \(s\) and the prescribed family \(h\).

* The support of \(s\) is finite.
* The support of `restriction h` across **all** tori is finite.
* `Invariant h` holds.

For necessity use `pair_support_finite` and `total_support_finite`
from the trace and determinant calculations. For sufficiency read the
signed table at `T.above t`. Its support lies in the trace image of the
support of the restriction, and invariance ensures that its pullback
agrees everywhere with the original values.

`exists_obstruction_iff` specializes to a prescribed compactly supported
identity-datum test \(f\) and fixed representatives and obstruction
characters satisfying `IsObstructionFamily`. Use `SL2.matching` with
`globalTorusTateNakayama` and take \(s=M.\mathrm{stable}(f)\). The
stable support condition holds automatically. For `FiniteTests h`,
`restriction_finite` deduces the second condition by applying
`AdelicTorus.exists_tests_iff` on the finitely many nonzero components.
`exists_simultaneous_iff` then leaves just inversion symmetry. The group
test is chosen before all representatives and obstruction families.
The converse uses the existence of such choices in `SL2.matching`.

This calculation concerns the regular elliptic rational equations with
the specified adelic measures. It makes no assertion of smooth local
transfer, factorization of the group test, or matching of a prescribed
pair at all central translates.
