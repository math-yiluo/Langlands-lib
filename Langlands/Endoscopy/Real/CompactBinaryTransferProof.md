# Normalized compact binary transfer to the point

`Langlands.Endoscopy.Real.compactBinaryTransfer` proves
[`CompactBinaryTransferStatement`](CompactBinaryTransferStatement.md).
For a fixed twisted orbit, write $K_t$ for its stabilizer, $\eta$ for a
two-sided Haar measure on $K_t$ and $\kappa$ for Haar measure on the point.
With a compatible quotient measure, the trace identity on every matching
pair holds exactly when
$$
\eta(K_t)=\kappa(\{()\}).
$$

The first part of [`compactBinaryFactor`](CompactBinaryFactorProof.md)
gives the unique perfect pairing. For $d<0$ and the given square root of
$d$ in $\mathbb C$, [`compactBinaryOrbital`](CompactBinaryOrbitalProof.md)
supplies a rotation chart $e:S^1\to G$ and `HasPointComparison` for each
stable section. In particular there is an element of sign $-1$ in the
full parameter centralizer. The chart uses the coordinate parameter $r=\sqrt{-d}$, so
$r^2=-d$ as required by the stabilizer and quotient formulas.

## Constructing synchronized measures

Let $m=\kappa(\{()\})$. This mass is finite and nonzero since the point
is compact and $\kappa$ is Haar. Take the right invariant Haar probability
$\rho$ on $K_t$ from `IsRotation.quotient_exists`. The proof sets
$\eta=m\rho$, using `IsHaarMeasure.smul` and preservation of right
invariance under scaling. Its total mass is $m$. This gives synchronization
by `IsRotation.synchronized_iff`. Indeed, the two elements of $K_t$ have
equal mass and the absolute angular derivative of $1-\theta$ is two.

For the scaled measure, the proof applies `compatibleMeasureExists` anew.
The chart makes $G$ compact, Hausdorff and second countable. The two-point
subgroup $K_t$ is closed, and `real_commute` turns left invariance of
$e_*\mu$ into right invariance. Thus the given circle Haar measure $\mu$
and the chosen stabilizer measure yield a compatible measure on
$K_t\backslash G$.

## Arbitrary stabilizer mass

Now let $\eta$ be any two-sided Haar measure on $K_t$ and $\nu$ any
compatible quotient measure. For continuous $f$, `IsRotation.quotient_scaled`
gives integrability with respect to $\nu$ of the orbit function multiplied
by $b=\eta(K_t)$. Finiteness of $K_t$ ensures that its Haar measure has
finite, nonzero mass. The proof cancels $b$ with `integrable_fun_smul_iff`.
By `existsUnique_matchesPoint` there is a unique matching test $F$.
The absolute factor for the trivial twist is one, so the matching equation
fixes its only value at the twisted orbital integral $O_t(f)$.

For any outer centralizer element, dual chart and perfect pairing, the
point trace is $mF(())=mO_t(f)$. Accordingly `transferIdentity_iff`
rewrites the common trace identity for the refined and arbitrary-extension
sums as `PointIdentity` at scalar $m$ in $\mathbb C$. The scalar criterion
in `HasPointComparison` says precisely that this holds if and only if the
complex images of $m$ and $b$ agree. Injectivity of `Complex.ofReal` and
symmetry of equality give $b=m$, which `IsRotation.synchronized_iff`
identifies with synchronization in both directions.

## Sources and scope

The outer coset and weighted sum follow Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
Appendix E.1, pp. 195–196, equation (ECR) (`agikms-2410-13504-v3-pdf`,
SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).
Kaletha, §7.2, (7.2.1), p. 51 (`kaletha-disconnected-2210-02519-v2`,
SHA-256 `8222d475faaccf2df5f3b2e5ba29d35e575feb6558c5e5d5ca93b00719270986`)
uses the right quotient in the matching formula. Inverting the conjugating
variable gives the left quotient used here. Kaletha–Mezo explain
synchronization via $1-\theta$ on p. 48 before Lemma 6.5.3 and use it for
matching on pp. 51–52 in the proof of Lemma 6.6.1
(`kaletha-mezo-2605-06922-v1-pdf`, SHA-256
`30ef61d5cb8797556d41b801b90eb2ce0f7bc05b1f7c6ea03c39b378290b2a2e`).
The equivalence for continuous tests, including necessity, is a deduction
for the compact binary model with trivial pure twist.
