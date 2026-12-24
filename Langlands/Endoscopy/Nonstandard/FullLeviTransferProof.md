# The paired Lie identity at the full Levi pair across local fields (proof)

The module `Langlands.Endoscopy.Nonstandard.FullLeviTransferProof` proves
`Langlands.Endoscopy.Nonstandard.FullLeviTransferStatement` (module
[FullLeviTransfer](FullLeviTransfer.md)) as the theorem
`Langlands.Endoscopy.Nonstandard.fullLeviTransfer`.

## Statement

Let $\psi : A \to B$ be an isogeny of based root data, $\rho$ a common action of a
finite group $\Gamma$, and $M$ the full Levi pair (`M.first = Set.univ`,
`M.second = Set.univ`). Let $F$ be a nonarchimedean local field with an unramified
quotient $\pi$ of its Galois group onto $\Gamma$, and $k$ a finite field with as many
elements as the residue field of $F$, of characteristic $p$. Assume that both
character lattices have rank at most $N$, that $2 < p$, `WaldspurgerGood N p`,
`ψ.LatticeCompatible p`, `WeightedFacetIndependenceStatement` and the Laurent
identity `LaurentPairedInput M k`. Then for all unramified stable Lie families $U, W$
over $F$ with an invariant first frame (`InvariantFrame ρ.first e`),
`U.stable b = W.stable c` whenever `PairedAt M U W b c`.

This is the field comparison of J.-L. Waldspurger, *L'endoscopie tordue n'est pas si
tordue* (2006 manuscript), §4.10, used for hypothesis (f) of the theorem in §4.11.

## Proof

The Laurent series field $L = k((t))$ carries the valuation
`LocalField.Laurent.valuativeRel` as a local instance. By
`ComparisonFields.laurent_char` it has characteristic $p$, the characteristic of $k$,
and $p$ is prime. By `LocalField.Laurent.residueCardinality_eq` its residue field has
as many elements as $k$.

1. Comparison data. `Weighted.rankUniformTransfer` for $F$ and $L$ gives comparison
   fields `R : ComparisonFields k π L`, the goodness `ρ.GoodAt p`, and for `R`:
   bijections $j$ (over $F$) and $j'$ (over $L$) of regular parameters that
   follow the toral transports (`MapsRegularParameters`), the simultaneous matching
   `PairedMatching M R.first R.second j j'`, and, for every four families
   $U, W$ over $F$ and $X, Y$ over $L$, measure systems $m, n, m_X, n_Y$ with the
   pairings along $j$ and $j'$, the rescalings `PairedRescaling M U W j m n`, and the
   individual facet comparison of stable values at matched parameters.
2. Laurent families. The helper `FullLeviTransferProof.exists_family` builds
   unramified stable Lie families $X$ and $Y$ over $L$ with the same induced diagrams
   as $U$ and $W$ (`X.A = U.A`, `Y.A = W.A`). It needs only that $p$ does not divide
   the Weyl group orders, which follows from `WaldspurgerGood` through
   `WaldspurgerGood.groupGoodAt`, and the Levi directions of $M$, which come from
   $U$ by `StableLieFamily.leviDirections`. Its node families come from the helper
   `FullLeviTransferProof.family`, which normalizes a local model with
   `LocalModelInputs` (`localModelInputs`). The local model comes from the helper
   `FullLeviTransferProof.localModel`, which repeats the construction in the proof of
   `LocalModel.localModelStatement`. That construction uses neither the condition
   that $p$ does not divide the order of $\Gamma$ nor `IsLevi`, and the helper omits
   both hypotheses. No condition on the order of $\Gamma$ is available here.
3. The Laurent identity. `LaurentPairedInput M k` applied to $X$ and $Y$ with the
   measures $m_X, n_Y$ gives `PairedLocalIdentity`. `PairedLocalIdentity.regular`,
   with `ToralIntegral.toralIntegralStatement`, the preservation of integrality by
   $j'$ from `PairedMatching`, and the pairing along $j'$, turns it into the
   identity $X$-stable $(z) = c_M \cdot Y$-stable $(j' z)$ at every regular parameter
   $z$ over $L$ (`PairedRegularIdentity`).
4. Transfer to $F$. Let `PairedAt M U W b c`. `PairedAt.graph` gives $j b = c$. The
   rescaling expresses `U.stable b` and `W.stable c` as the same positive multiple of
   the stable values for $m$ and $n$. `PairedMatching` gives a parameter $z$ over $L$
   matched with $b$, and the facet comparison, with
   `WeightedFacetIndependenceStatement` for both members, identifies the stable
   values for $m$ at $b$ and for $n$ at $j b$ with those for $m_X$ at $z$ and $n_Y$ at
   $j' z$. Step 3 relates the latter two.
5. Coefficient one. The helper `FullLeviTransferProof.coefficient_eq_one` shows
   `ρ.coefficient M = 1` at the full Levi pair: the coefficient is the quotient of the
   relative index by itself, and this index is positive by `coefficientPositive`.
