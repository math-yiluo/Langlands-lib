# Compact truncation estimates for the prescribed trace

Write $P_n(f)=\int f_0 D_n\,d\mu$ for the pairing of a test restricted to the
norm-one subgroup with a sequence of scalar functions. Write $P_c(f)$ for the
pairing with a prescribed value $c$ on a set $S$. `CutoffBounds` asks for two
estimates.

* For one weight $w$ as in `weightedSlice` and real constants $C,B$, every test
  $f$ satisfies $|P_n(f)|\le C\|f_0w\|_2+B$ at arbitrarily large indices $n$.
* For a real constant $B'$, every test supported in $S$ satisfies
  $|P_n(f)-P_c(f)|\le B'$ at arbitrarily large indices.

The constants are independent of the test. The indices can depend on it, and
can differ between the two estimates. The pairings use Lean's total integral.
In the application each truncated density is continuous and the local comparison
is made against a continuous function on the region of support.

## Passage to the limit

Assume $P_n(f)\to T(f)$ for every $f$, with $T$ complex linear. Each bound passes
to the limit since the corresponding closed interval contains the norm at
arbitrarily large indices. Apply this also to all positive multiples of $f$.
A strict excess over the homogeneous bound would be amplified beyond the fixed
additive constant. For the local comparison the homogeneous bound is zero and
the supported tests are closed under scaling. Conversely, the resulting exact
bounds on the limits imply both estimates with additive constants one.
`cutoffBounds_iff` uses `hasSliceDensity_iff_weightedSlice` for inner type to
identify the global bound with existence of a density for $T$. The local part
`boundedDiscrepancy_iff` needs only scalar convergence and homogeneity.

## Ordinary character application

For Haar measure, a continuous negative action, `IsConnectedRealPoints`, a compact
Cartan, a unitary lift of the oriented class and a nonzero vector, take $D_n$ to
be `cutoffCharacter` at a fixed first test along any compact exhaustion.
`tendsto_slicePairing_cutoffCharacter` supplies convergence. `traceAverage_eq`
expresses the limit as a scalar multiple of `traceFunctional`. Thus the two
estimates are equivalent to `MatchesLocalAverage`. For an open set, continuous
prescribed values there and a first test in `unitPairingTests`,
`cutoffBounds_iff_existsUnique` applies `matchesLocalAverage_iff` to identify the
estimates with existence of a unique lift having the given trace restriction.

Finally `RotationModel.existsUnique_realizesRegular_cutoff_iff` applies this
comparison with `MatchesLocalAverage` to `existsUnique_realizesRegular_common_iff`
under the same discrete, stable rotation hypotheses. `rowLifts_nonempty` provides
the auxiliary lifts. With a fixed common normalizing test and exhaustion, unique
realization on the regular locus is equivalent to both estimates for one nonzero
vector in each oriented class. This gives a criterion and does not prove the two
estimates for the ordinary character.
