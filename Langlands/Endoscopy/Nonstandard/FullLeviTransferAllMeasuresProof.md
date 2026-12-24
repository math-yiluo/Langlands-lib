# Transfer at the full Levi pair for all centralizer measures (proof)

The module `Langlands.Endoscopy.Nonstandard.FullLeviTransferAllMeasuresProof` proves
`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.FullLeviTransferStatement`
(module [FullLeviTransferAllMeasures](FullLeviTransferAllMeasures.md)) as the theorem
`Langlands.Endoscopy.Nonstandard.PrescribedDiagrams.AllMeasures.fullLeviTransfer`.

## Statement

Let $\psi : A \to B$ be an isogeny of based root data, $\rho$ a common action of a
finite group $\Gamma$, and $M$ the full Levi pair (`M.first = Set.univ`,
`M.second = Set.univ`). Let $F$ be a nonarchimedean local field with an unramified
quotient $\pi$ of its Galois group onto $\Gamma$, and $k$ a finite field with as many
elements as the residue field of $F$, of characteristic $p$. Assume the following:

- both character lattices have rank at most $N$;
- $2 < p$, `WaldspurgerGood N p` and `ψ.LatticeCompatible p`;
- $p$ does not divide the order of $\Gamma$;
- `WeightedFacetIndependenceStatement`;
- the Laurent input `PrescribedDiagrams.AllMeasures.LaurentPairedInput M k`.

The Laurent input says the following. Fix an unramified quotient of the Galois group
of $k((t))$, a real frame and two induced diagrams. Suppose that the characteristic is
good for the action, does not divide the order of $\Gamma$, and the first frame is
invariant. Then some unramified families $X, Y$ over $k((t))$ with these diagrams
satisfy `PairedLocalIdentity` for every choice of their centralizer measures. The
conclusion: for all unramified stable Lie families $U, W$ over $F$ with an invariant
first frame (`InvariantFrame ρ.first e`), `U.stable b = W.stable c` whenever
`PairedAt M U W b c`.

This is the field comparison of J.-L. Waldspurger, *L'endoscopie tordue n'est pas si
tordue* (2006 manuscript), §4.10, used for hypothesis (f) of the theorem in §4.11.

## Proof

The proof follows that of `fullLeviTransfer` in
[FullLeviTransferProof](FullLeviTransferProof.md), with one difference: the Laurent
families come from the hypothesis, not from a construction of local models.

The Laurent series field $L = k((t))$ carries the valuation
`LocalField.Laurent.valuativeRel` as a local instance. By
`ComparisonFields.laurent_char` it has characteristic $p$, the characteristic of $k$,
and $p$ is prime. By `LocalField.Laurent.residueCardinality_eq` its residue field has
as many elements as $k$.

1. Comparison data. `Weighted.rankUniformTransfer` for $F$ and $L$ gives three things.
   First, comparison fields `R : ComparisonFields k π L`. Second, the goodness
   `ρ.GoodAt p`. Third, for `R`, the following data:
   - bijections $j$ (over $F$) and $j'$ (over $L$) of regular parameters that follow
     the toral transports (`MapsRegularParameters`);
   - the simultaneous matching `PairedMatching M R.first R.second j j'`;
   - for every four families $U, W$ over $F$ and $X, Y$ over $L$: measure systems
     $m, n, m_X, n_Y$ with the pairings along $j$ and $j'$, the rescaling
     `PairedRescaling M U W j m n`, and the individual facet comparison of stable
     values at matched parameters.
2. Laurent families. The Laurent input, applied over `R.other` to the induced diagrams
   `U.A` and `W.A`, gives the unramified families $X$ and $Y$ over $L$ with
   `X.A = U.A` and `Y.A = W.A`. Its premises come from three places: `ρ.GoodAt p`
   from step 1, the hypothesis that $p$ does not divide the order of $\Gamma$, and
   the invariance of the frame. The input also gives the identity for all measure
   systems on $X$ and $Y$.
3. The Laurent identity. Step 1 applied to $U, W, X, Y$ chooses measure systems
   $m_X, n_Y$ on $X$ and $Y$ that are paired along $j'$. The Laurent identity for
   these measures is `PairedLocalIdentity M (X.withMeasures m_X) (Y.withMeasures n_Y) p`.
   `PairedLocalIdentity.regular` turns it into the identity
   $X_{m_X}$-stable $(z) = c_M \cdot Y_{n_Y}$-stable $(j' z)$ at every regular
   parameter $z$ over $L$ (`PairedRegularIdentity`). It uses
   `ToralIntegral.toralIntegralStatement`, the preservation of integrality by $j'$
   from `PairedMatching`, and the pairing along $j'$. Here $X_{m_X}$ is $X$ with the
   measures $m_X$, and the same for $Y_{n_Y}$. Unramifiedness passes to
   `X.withMeasures m_X` by `withMeasures_unramified`.
4. Transfer to $F$. Let `PairedAt M U W b c`. `PairedAt.graph` gives $j b = c$. The
   rescaling expresses `U.stable b` and `W.stable c` as the same positive multiple of
   the stable values for $m$ and $n$. `PairedMatching` gives a parameter $z$ over $L$
   matched with $b$. The facet comparison, with `WeightedFacetIndependenceStatement`
   for both members, identifies two pairs of stable values: those for $m$ at $b$ with
   those for $m_X$ at $z$, and those for $n$ at $j b$ with those for $n_Y$ at
   $j' z$. Step 3 relates the values for $m_X$ and $n_Y$.
5. Coefficient one. `FullLeviTransferProof.coefficient_eq_one` shows
   `ρ.coefficient M = 1` at the full Levi pair: the coefficient is the quotient of the
   relative index by itself, and this index is positive by `coefficientPositive`.

The identity for all measure systems is what step 3 needs. The measure systems
$m_X, n_Y$ are chosen by `rankUniformTransfer` and are not the families' own measures.
`PairedAt` requires the measures of both families to be compatible (`Uses` and
`PairedHaar`), so an identity for the families' own measures alone would give no
information when those measures are not compatible.
