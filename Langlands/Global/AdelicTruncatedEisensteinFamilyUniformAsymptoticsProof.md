# Lapid's Proposition 1 for holomorphic families, uniformly in the central parameter

`Langlands.Global.localTruncatedEisensteinFamilyUniformAsymptotics` proves
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`. For every number field \(F\),
connected reductive \(G\), maximal split torus and generic cocharacter, it gives one maximal
compact subgroup \(K\) of \(G(\mathbb A)\) in good position (Iwasawa decompositions for the
minimal and every standard parabolic, and \(P_0(\mathbb A) \cap K\) commuting with the positive
torus of every Siegel setup). For this \(K\) two statements hold.

1. Lapid's Proposition 1 (formula (2)) for holomorphic families \(E\), \(E'\) of Eisenstein
   series induced from square-integrable forms, on a compact set \(C\) of pairs of full imaginary
   parameters \((i e(x_1), i e'(x_2))\) with equal central components, where \(i e(x_1)\) lies in
   \(D_E \cap D_M\) and \(i e'(x_2)\) in \(D_{E'} \cap D_{M'}\). Here \(D_E\), \(D_{E'}\) are the
   domains of holomorphy of the Eisenstein combinations and \(D_M\), \(D_{M'}\) those of the
   coefficients in the expansions of the intertwined inducing vectors. There are \(\delta > 0\), \(B\) and a cone threshold \(t_0\) such that, for every
   \(T = \sum_j \tau_j \mathrm{gen}_j\) in the cone with \(\sum_j \tau_j \ge t_0\), both
   truncations are square integrable for every pair in \(C\). The bound
   \(|J(T) - M(T)| \le B e^{-\delta \sum_j \tau_j}\) holds, with these common constants, at every
   pair in \(C\) at which all denominators of the main term \(M(T)\) are nonzero.
2. For a compact set \(C\) of coordinates with \(i e(x) \in D_E\) for all \(x \in C\), and every
   sufficiently regular \(T\), the map
   \((x, q) \mapsto \Lambda^T E(i e(x))(q)\) is almost everywhere strongly measurable for the
   product of Lebesgue measure restricted to \(C\) and the quotient measure on
   \(G(F) \backslash G(\mathbb A)^1\). Each \(\Lambda^T E(i e(x))\) is square integrable there,
   and its squared \(L^2\) norm has a bound uniform in \(x \in C\).

## Proof

The Lean proof is one application of the reduction
`localTruncatedEisensteinFamilyUniformAsymptotics_of` to three Library theorems:

- `localTruncatedEisensteinFamilyRemainderPolyExp`, which proves
  `LocalTruncatedEisensteinFamilyRemainderPolyExpStatement`: on a compact set of parameter
  pairs as in 1, at each pair at which all denominators of the main term are nonzero,
  \(J(T) - M(T)\) agrees beyond a common threshold with a polynomial exponential
  \(\sum_k P_k(T) e^{\lambda_k(T)}\) in \(T\); the real parts of the \(\lambda_k\) lie in one
  common finite set, and \(\sum_k (\deg P_k + 1)\) has one common bound, while the number of
  summands, the degrees and the exponents may vary with the pair;
- `localTruncatedEisensteinFamilyLocallyUniformL2`, the \(L^2\) bounds for the truncated
  holomorphic combinations, uniform for coordinates \(x\) in a compact set with
  \(i e(x) \in D_E\) and truncation parameters in a compact set of sufficiently regular ones;
- `localTruncatedEisensteinFamilyJointMeasurability`: for a compact set \(C\) of coordinates with
  \(i e(x) \in D_E\) for all \(x \in C\) and every sufficiently regular \(T\), almost everywhere
  strong measurability of \((x, q) \mapsto \Lambda^T E(i e(x))(q)\) for the product of Lebesgue
  measure restricted to \(C\) and the quotient measure on \(G(F) \backslash G(\mathbb A)^1\).

The remainder theorem supplies the subgroup \(K\). The \(L^2\) and measurability theorems hold
for any \(K\) with the Iwasawa and positive-torus properties of the conclusion, so they apply to
the same \(K\).

Inside the reduction, the polynomial-exponential expression gives a common multiplicity bound and
a finite set of exponent real parts that are strictly negative on each cone generator. The main
term has purely imaginary exponents. The compact-uniform \(L^2\) bounds for both factors bound the
truncated inner product on a box of regular truncation parameters. The split form of Lapid's
Lemma 3 then gives exponential decay of \(J(T) - M(T)\) with constants common to all pairs in the
compact set (whose parameters include the common central component) at which the denominators
of the main term are nonzero. At pairs where a denominator vanishes only the square
integrability is asserted; Lapid treats such pairs by extending the main term smoothly (§7,
p. 325), which is not part of the statement proved here. For the second conjunct, the \(L^2\)
bound is specialized to a single truncation parameter and combined with the joint
measurability, beyond the larger of the two thresholds.
[Reduction and its proof](AdelicTruncatedEisensteinFamilyUniformAsymptoticsReduction.md)

## Sources

The decay argument is the application of Lemma 3 at the end of §7 of E. Lapid, *On Arthur's
asymptotic inner product formula of truncated Eisenstein series*, in *On Certain L-Functions*,
Clay Math. Proc. 13 (2011), pp. 309–331, registered as
`lapid-2011-asymptotic-inner-product-truncated-eisenstein`; see pp. 317 and 323–325. The
remainder theorem follows the two limits of §7, pp. 323–325, and Lemma 1 (§4, p. 316). The
compact-uniform \(L^2\) theorem uses Arthur's fixed-level truncation estimate with weighted
derivative bounds for holomorphic combinations. The joint measurability theorem uses the quotient
and continuation argument for the entire inducing coefficients and the holomorphic Eisenstein
combination on its domain. The four conditions on \(K\) are the properties of a maximal compact
subgroup admissible relative to \(M_0\) used here (J. Arthur, *The trace formula in invariant
form*, Ann. of Math. 114 (1981), 1–74, registered as `arthur-1981-trace-formula-invariant-form`,
§1, p. 9), Lapid's good position.

[Remainder theorem](AdelicTruncatedEisensteinFamilyRemainderPolyExpProof.md) ·
[Locally uniform \(L^2\) proof](AdelicTruncatedEisensteinFamilyLocallyUniformL2Proof.md) ·
[Joint measurability proof](AdelicTruncatedEisensteinFamilyJointMeasurabilityProof.md)
