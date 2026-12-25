# Inverting each proper term on the fibre

The theorem `properFibre` proves `ProperFibreStatement` from the module
`Langlands.Stabilization.Spectral.ProperFibre`. Its hypotheses are the
results bundled in `SliceInputs`, used below by their fields.

## A compact fixing subgroup

The field `regular` (the restricted slice result), applied with the
fields `translate` and `level` to the factors of the restricted tensor
$f$ at the restricted level, shows that $f$ is an adelic test function and is
Fourier regular on the slice. An adelic test function is left invariant
under an open subgroup of the finite adelic points. The private lemma
`compactFixer` intersects this subgroup with
`FiniteAdelicGroupPoints.compactOpenSubgroup`. The intersection $C$ is
closed in a compact set and is therefore compact, and $f$ is still left
invariant under its image $K$ in the adelic points. That image is
compact because the map `ofFinite` is continuous.

## One selected subspace

The private lemma `oneFibre` treats a single selected subspace $W_j$ of
a separable isometric representation $\rho$ that is trivial on the split
lift `B.lift`. It assumes elliptic rows for $\rho$ at the compact
subgroup $K$ and a linear isometry $U$. Then `EllipticRows.traceNormEstimate`
gives trace class of each frequency compression and an integrable
majorant of the trace norms in every Hilbert basis. The identity
`Slice.integrated_eq` rewrites the frequency compressions
$W_j\,\rho(\mathrm{test}(f)_p)\,U$ as the compressions of the height
Fourier transform. Fix a countable Hilbert basis of $W_j$. The fields
`traceClass` and `norms` then yield `FourierInput`. This contains trace
class of the compression of $\rho(k)U$ on the fibre, where
$k(g)=\mathrm{splitTest}(f)(g,0)$. The lemma
`FourierInput.integral_trace` gives the integrability of the frequency
traces and the equality of their integral with the trace on the fibre.

## Each regular pair

The twist is geometric, so it preserves the canonical subgroup. With
the fixed-height condition of the datum, the field `induced` therefore
shows that each induced representation $\rho_P$ is separable and trivial
on the split lift. The hypothesis `HasEllipticSelection` applied to $C$
supplies elliptic rows for $\rho_P$ and the selected spans of all labels.
For a regular pair $i$, apply `oneFibre` with $\rho_P$, the selected span
of the distinguished label $s$ and the isometry `twistOp i`. This proves
the first conjunct of the statement.

## The weighted sums

For realizing maps $T$ and $J$, the field `identification` writes `mwSum`
at each frequency as the finite sum over regular pairs of the proper
coefficients times the frequency traces. The lemma
`integral_weighted_sum` integrates this finite sum term by term with the
identities of the previous step. This gives integrability and the
coefficient-weighted sum of the traces $\operatorname{tr} X_i$.

For the last conjunct, assume `LeviWeylCountStatement`. The field
`weights` (the proper coefficient result) applies to the representative
`Quotient.out` of each regular class. It identifies the proper
coefficient with the weight `mwWeight` of this representative and, under
the count, `mwWeight` with the product of the size of the rational Weyl
orbit of the Levi and the semistandard weight `arthurWeight`. Summing
these terms gives `ProperFamily.orbitSum`.
