# Unit matching for unramified cyclic induction from the fundamental lemma

Henniart–Herb, *Automorphic Induction for GL(n) (over Local Nonarchimedean
Fields)*, §7.8 (printed pp. 169–170), use the fundamental lemma of
Waldspurger (*Sur les intégrales orbitales tordues pour les groupes
linéaires : un lemme fondamental*, 1991) at unramified places. For an
unramified cyclic extension \(Q/P\) the unit element of the spherical Hecke
algebra of \(\mathrm{GL}_{nd}(P)\) matches the unit element of that of
\(\mathrm{GL}_n(Q)\). This module derives this unit case from the Library
proposition `CyclicInductionFundamentalLemmaStatement` (module
`Langlands.BaseChange.CyclicInductionFundamentalLemmaStatement`). The
conclusion is written in the form `AreWeightedTransferMatching` with the
transfer factor `algebraInductionTransferFactor`, the form used for
algebras, and the Haar measures are arbitrary apart from the normalization.
The module does not prove the fundamental lemma: it is a premise of the
statement.

## Auxiliary results

- `haar_eq_of_standardMaximalCompact`: over a nonarchimedean local field
  \(F\), two Haar measures on \(\mathrm{GL}_n(F)\) that give
  `standardMaximalCompact F n` \(= \mathrm{GL}_n(\mathcal O_F)\) volume one
  are equal. The proof uses uniqueness of Haar measure in a second countable
  locally compact group (`isMulLeftInvariant_eq_smul`).
- `coe_sphericalOpenSubgroup`: for a finite extension \(F\) of
  \(\mathbb Q_p\), the spherical subgroup `sphericalOpenSubgroup F r` of
  \(\mathrm{GL}_{r+1}(F)\) and `standardMaximalCompact F.Carrier (r + 1)`
  have the same elements.
- `sphericalHeckeAlgebra_one_eq_indicator`: the unit of
  `SphericalHeckeAlgebra F r`, as a function, is the indicator of
  \(\mathrm{GL}_{r+1}(\mathcal O_F)\). It is the standard Hecke element of
  the identity double coset (`standardHeckeElement_zero`,
  `standardHeckeElement_apply`), and that double coset is the subgroup
  itself.

All groups over \(p\)-adic fields carry the canonical topologies of the
fields (`heckeFieldTopology` and the related local instances), as in
`CyclicInductionFundamentalLemmaStatement`.

## Main theorem

`areWeightedTransferMatching_unit_of_fundamentalLemma` takes
`CyclicInductionFundamentalLemmaStatement` and the following data:

- finite extensions \(P \subseteq Q\) of \(\mathbb Q_p\) (as `PadicField`s)
  with equal ramification indices, and a generator \(\sigma_0\) making
  \(Q/P\) cyclic of degree \(d\);
- \(n > 0\) with \(nd < p\);
- a character \(\kappa\) of \(P^\times\) whose kernel is the norm group of
  \(Q\);
- a \(P\)-basis `bas` of \(Q\) such that \(|x| \le 1\) exactly when all
  coordinates of \(x\) have absolute value at most one;
- \(e_0 \in Q\) with \(|e_0| = 1\) and
  \(\sigma_0 e_0 = (-1)^{n(d-1)} e_0\);
- Haar measures \(\mu_G\) on \(\mathrm{GL}_{nd}(P)\) and \(\mu_H\) on
  \(\mathrm{GL}_n(Q)\) giving \(\mathrm{GL}_{nd}(\mathcal O_P)\) and
  \(\mathrm{GL}_n(\mathcal O_Q)\) volume one.

It concludes that the indicators of \(\mathrm{GL}_{nd}(\mathcal O_P)\) and
\(\mathrm{GL}_n(\mathcal O_Q)\) match for the restriction embedding
`algebraRestrictionEmbedding bas n`, the weight \(\kappa \circ \det\), the
transfer factor
`algebraInductionTransferFactor (LocalField.residueNormalizedAbsoluteValue P.Carrier) bas κ σ₀ e₀`
and \(\mu_G\), \(\mu_H\).

Proof. Write \(n = r + 1\) and \(d = e + 1\), and put
\(r_G = (r+1)e + r\), so that \(r_G + 1 = (r+1)(e+1)\) holds by
definition. The theorem `unramifiedInductionHeckeHom` gives a Hecke algebra
homomorphism \(b\) with `IsUnramifiedInductionHeckeHom`. The fundamental
lemma, applied to the unit \(\varphi = 1\), says that \(1\) and
\(b(1) = 1\) are \(\kappa\)-matching for the spherical Haar measures. Since
\(r_G + 1 = (r+1)(e+1)\) holds by definition, the reindexing in the
fundamental lemma is the identity map. By
`sphericalHeckeAlgebra_one_eq_indicator` the two units are the indicators
of the integral subgroups. By `haar_eq_of_standardMaximalCompact` the
spherical Haar measures are \(\mu_G\) and \(\mu_H\). Finally
`algebraInductionTransferFactor_eq_inductionTransferFactor` and
`areWeightedTransferMatching_iff_areKappaMatching` translate
\(\kappa\)-matching into `AreWeightedTransferMatching`.

## Statement

`CyclicInductionFieldUnitMatchingStatement` (universe levels `u` of \(P\)
and `v` of \(Q\)) is the implication from
`CyclicInductionFundamentalLemmaStatement.{u, v}` to the conclusion of the
main theorem, for all the data above. `cyclicInductionFieldUnitMatching`
proves it by `areWeightedTransferMatching_unit_of_fundamentalLemma`.
