# Exchange on classes and good types

The theorem `fieldExchange` proves `FieldExchangeStatement`. That
statement is the label comparison for the exchange of the Deligne and
Arthur special linear factors in AGIKMS §6.3. The proof has two steps.
First, `fieldExchangeOf` derives `FieldExchangeStatement` from any proof
of `StarCatalogStatement`. Then `fieldExchange` applies it to the theorem
`starCatalog` of the module `StarCatalogProof`. The only input
`fieldExchangeOf` takes from `StarCatalogStatement` is its second part:
the block characters at a single key are linearly independent.

## Comparison of two field representations

The private lemma `FieldExchange.compare` takes representations $\sigma$
of dimension $m$ and $\rho$ of dimension $n$ such that the pairs
$(m,[\sigma])$ and $(n,[\operatorname{swap}\rho])$ are equal. Equality of
the first components gives $m = n$. Equality in the quotient then gives
an invertible matrix $g$ with
$g\,\sigma(z) = \operatorname{swap}\rho(z)\,g$ for every $z$. There are
two conclusions.

- **Characters.** A trace is unchanged by conjugation, so the character
  of $\sigma$ at $((w,d),a)$ equals the character of $\rho$ at
  $((w,a),d)$.
- **Parity.** Suppose $\rho$ has parity $\varepsilon$ for the conjugation
  data extended trivially over both special linear factors
  (`ConjugationData.prodTrivial` taken twice). The same nondegenerate
  bilinear form shows that $\operatorname{swap}\rho$ has parity
  $\varepsilon$. The extended conjugation acts trivially on the special
  linear factors, so the invariance condition for
  $\operatorname{swap}\rho$ at $((w,d),a)$ is the condition for $\rho$ at
  $((w,a),d)$. The distinguished element of the extended data has
  identity in both special linear slots, so the symmetry relation is
  unchanged. Finally, $g$ takes $\sigma$ to $\operatorname{swap}\rho$ by
  change of basis, and `parityChangeBasis` carries the parity back to
  $\sigma$.

## Construction of the permutation

Fix `M : StarFieldModels P B`, `A : PacketCoordinates B` and the closure
hypothesis. Then:

1. **Compatibility.** `GroundCompatible M.models` follows from the field
   `M.agrees`, which says that every common Weil coordinate is the image
   of the ground element under `P.base`, and from injectivity of
   `P.base`. Now `StarCatalogStatement` applies to `M.models`, and its
   second part says the block characters at `A.base` are linearly
   independent.
2. **Choice.** Choose $s(b)$ with `M.Swapped b (s b)` for every label $b$.
3. **Exchange at every key.** At each key `x`, write a Weil element as the
   inverse image of a common one under `M.models.weil`. The field
   `M.models.trace` then turns the character formula at `x` into the
   formula from `compare`.
4. **Involution.** Apply the formula of step 3 twice at `A.base`. The
   character of $s(s(b))$ equals the character of $b$, so linear
   independence gives $s(s(b)) = b$. Hence $s$ is a permutation and its
   own inverse.
5. **Good labels.** The equivalence `M.good` expresses the good-type test
   as parity for the sign `M.sign`. The parity part of `compare` sends
   good labels to good labels. With step 3, this proves `ExchangesAt B x s`
   for every key `x`.
6. **Uniqueness.** Let $r$ be another permutation with
   `ExchangesAt B x r` at every key. At `A.base`, the character of $r(b)$
   equals the character of $s(b)$, since both are the character of $b$
   with the special linear arguments exchanged. Linear independence gives
   $r = s$.
