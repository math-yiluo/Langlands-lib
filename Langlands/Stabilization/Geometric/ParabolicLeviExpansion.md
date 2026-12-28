# From the Levi expansions to the three parabolic distributions

`GeometricLeviExpansion.ParabolicData.parabolic` constructs the distributions
on p. 18 of J. Arthur, *A stable trace formula III. Proof of the main
theorems*, §2, from the Levi expansion of *A stable trace formula I. General
expansions*, §§2 and 10. The comparison uses the normalizations of
`GeometricLeviExpansion` for I, Theorem 10.1, pp. 131–136. In particular the
factor at \(M\) is the **ratio** \(|W_0^M|/|W_0^G|\), as in III.

## The proper Levi terms

Fix a coefficient case \(A\), its proper Levi family \(L\) and an expansion
\(X\) for \(L\). The structure `ParabolicData` supplies the positive order
of the common ambient Weyl group and identifies it with the order in each
marked action. It also supplies the invariant weighted linear forms and
the `LowerFamilies` used in the recursion at each proper Levi. Each
`ParabolicRow` uses the given Levi embedding, the common places and the
compatible central data. It takes the order for \(M\) from the kernel of
the stabilizer projection of `X.weyl`, and \(I_M^{\mathcal E}\) and the
stable weighted forms from `X.I` and `X.S`. `ratio` verifies the
normalization after enumerating the finite family by an initial segment
of the natural numbers.

`invariantPar` identifies the unrestricted ordinary sum with its expression
in the Levi coordinates. `endoscopicPar` uses `Covers` on each proper Levi
to restrict the endoscopic sum to \(\Gamma^{\mathcal E}(M,V,\zeta)\).
Every discarded coefficient is zero.

## Stable labels

Each proper representative contributes its auxiliary extension, torus,
character, basis and rational weight from the transfer family. The equation
`LowerFamilies.uses` identifies the stable orbital coefficient on that
extension with the coefficient of the pair in the recursion. For a
quasi-split \(M\) there is one additional identity representative with
weight one. For this representative the two presentations use different
sets of indices. The row in I uses the stable orbital domain of the inner
Levi family, whereas `LeviEndoscopicTerm` uses the full stable basis.
Under the restriction laws on the inner Levis, `orbitalSupport` gives
\[
 L_M.\Delta=L_M.\Delta^{\mathcal E}\cap D_M.\Delta.
\]
`principal` extends the weighted linear forms by zero from the left hand
side to \(D_M.\Delta\). `principal_sum` restricts to the range of the
inclusion and reindexes along that injection. Thus `datum_sum` gives the
same weighted contribution in both presentations. `stablePar` then changes
the two finite enumerations to recover exactly `X.stableSum`.

## Application and induction

For a test \(f\), `expansions` separates the full-group term from each
trace. The remaining sum for the invariant trace is `invariantPar`,
for the endoscopic trace `endoscopicPar`, and for the quasi-split residual
`stablePar`. The inputs are the independent invariant expansion on the
ordinary domains, support there at the proper Levis, the inner restriction
laws and `X.Inputs T f`. The latter includes the proper Levi support and
induction hypotheses, transfer, matched smaller traces, the quasi-split
invariant identification and the orbit comparisons used in I, Theorem
10.1. `geometricLeviExpansion` gives the two differences after subtracting
the orbital forms. `geometricExpansion` expands those forms over the full
bases and deduces finite evaluated support from `FormSupport`.
No exchange of infinite sums is needed.

The later local step is separate. `ordinary_laws` uses the primed global
comparison on the proper Levi, from III (1.4), with support on orbital
indices and equality of the two weighted integrals there, including at
singular indices. `stable_laws` transports the vanishing for proper data
and stability at the distinguished datum to the finite enumeration. For
this use \(G\) and its Levis are quasi-split. These two lemmas apply the
local conclusions used on III p. 128. The proof of `expansions` uses neither
of them and makes no appeal to the primed global theorem at \(G\).
