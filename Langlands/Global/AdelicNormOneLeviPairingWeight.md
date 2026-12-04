# The split-central weight in the norm-one Levi pairing

The module `Langlands.Global.AdelicNormOneLeviPairingWeight` compares the weighted
integral over the full Levi quotient with the integral over its norm-one part.
Throughout, \(G\) is a connected reductive group over a number field \(F\) with a
maximal split torus, \(\nu\) is a generic cocharacter, and \(K\) is a compact subgroup
of \(G(\mathbb A)\) in good position for the minimal parabolic. The real-linear
restriction \(X_F(P_0)\otimes\mathbb R \to X_F(T)\otimes\mathbb R\) is assumed to be
bijective. The standard parabolics come from
`StandardParabolicFamily.ofMaximalSplitTorus`. For a set \(P\) of simple roots, write
\(M_P\) for the Levi of the standard parabolic \(Q_P\), \(M_P(\mathbb A)^1\) for its
norm-one subgroup and \(\iota_P : M_P \to G\) for the Levi inclusion.

## Statements

`leviParabolicRationalSubgroup_comap_normOne`. Let \(R \subseteq P\). The group
`leviParabolicRationalSubgroup i ν R Q_P` consists of the rational points of \(M_P\)
whose image lies in the rational points of the standard parabolic \(P_R\) of \(G\). Its
inverse image in \(M_P(\mathbb A)^1\) is `parabolicRationalNormOneSubgroup` of the
intrinsic lower parabolic of \(M_P\) indexed by \(R\).

`exists_leviWeightedTerm_eq_normOne`. Fix \(P\), a Haar measure \(\mu_M\) on
\(M_P(\mathbb A)\), a real-linear isomorphism
\(e : \mathbb R^n \cong X_F(P_P)\otimes\mathbb R\) and an integrable, measurable
\(\beta : \mathbb R^n \to \mathbb R\). For \(m \in M_P(\mathbb A)\) let \(Y(m)\) be the
\(e\)-coordinates of the character logarithm of \(m\). Then there is \(c > 0\) with the
following property. Let \(R \subseteq P\), let \(T\) be a truncation parameter and let
\(\omega\) be a complex parameter. Let \(\varphi,\psi\) be continuous functions on
\(G(\mathbb A)\), left invariant under \(U_P(\mathbb A)M_P(F)\). Let \(x, x'\) be complex
characters of \(P_P\) with \(x + \overline{x'} = 0\) such that, for \(a\) in the
canonical split centre of \(M_P(\mathbb A)\) (`RestrictionSplitCentre.canonicalSubgroup`),
\[
  \varphi(\iota_P(a)z) = a^{x}\varphi(z), \qquad \psi(\iota_P(a)z) = a^{x'}\psi(z).
\]
Let \(\kappa(g,m)\) be `leviPairingKernel` for \(R \subseteq P\), \(T\), \(\omega\),
\(\varphi\), \(\psi\) at \(\iota_P(m)\) and \(g \in K\). Assume \(\kappa\) is integrable on
\(K \times \Gamma_R^1\backslash M_P(\mathbb A)^1\) for the product of the compact Haar
probability and the Haar quotient measure, where \(\Gamma_R^1\) is the group of the first
statement. Then \((g,m) \mapsto \beta(Y(m))\,\kappa(g,m)\) is integrable on
\(K \times \Gamma_R\backslash M_P(\mathbb A)\), where \(\Gamma_R\) is
`leviParabolicRationalSubgroup i ν R Q_P` and the quotient measure
`leviParabolicQuotientMeasure` is induced by \(\mu_M\). Moreover
\[
  \int \beta(Y(m))\,\kappa(g,m) = c \Big(\int_{\mathbb R^n}\beta\Big)
    \int_{K \times \Gamma_R^1\backslash M_P(\mathbb A)^1} \kappa .
\]
The constant \(c\) depends only on \(P\), \(\mu_M\) and \(e\). In particular the
statement covers weights of integral zero.

## Proof

The first statement follows from the rational-point characterization of the intrinsic
parabolic (`rationalNormOne_mem_of_map_mem`,
`exists_rational_of_mem_parabolicRationalNormOne` and `rationalImage_familyParabolic`).

For the second, the subgroup \(\Gamma_R\) is regarded as a subgroup of
\(M_P(\mathbb A)\). It is discrete as a subgroup of the rational points, and it lies in
the norm-one group. The kernel \(\kappa\) is measurable (`measurable_leviPairingKernel`)
and left invariant under \(\Gamma_R\) (`leviPairingKernel_rational_mul`). It is also
invariant under the positive split-central points
\(b \mapsto\) `positivePointMap`\((b)\). Such a point adds the same vector to both
projected heights and preserves the relative cutoff
(`exists_height_canonical_mul_family`, `leviPairingKernel_mul_of_height_add`). The two
truncated forms transform by their central characters
(`relativeTruncation_canonical_mul_family`), and the product of the first character
with the conjugate of the second is \(a^{x+\overline{x'}} = 1\).

With these inputs, `integrable_iff_and_integral_weight_eq` decomposes the quotient
integral into the norm-one quotient and the normalized positive Haar measure of the
split component. Its factor is the Haar scalar factor \(c_M\) of \(\mu_M\). The torus
coordinate homeomorphism sends the normalized positive Haar measure to \(c_A\) times
Lebesgue measure on \(\mathbb R^n\). Fubini for the product of the kernel and the
weight (`integral_prod_mul`) then gives the statement with \(c = c_M c_A\). The
norm-one quotient integral is computed on a fundamental domain, which the quotient map
carries measure-preservingly onto the Haar quotient measure.

## Provenance

This is the factor that appears when Lapid's regularized Levi integral is decomposed
along the split centre: [E. Lapid, *On Arthur's asymptotic inner product formula of
truncated Eisenstein series*, §7, p. 324](https://www.claymath.org/library/proceedings/cmip013c.pdf#page=333).
The statement above is the measure-theoretic form used in the Library, derived from the
split-centre integration formula `integrable_iff_and_integral_weight_eq`.
