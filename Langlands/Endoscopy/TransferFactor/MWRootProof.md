# Proof of the ordinary root comparison

The module `Langlands.Endoscopy.TransferFactor.MWRootProof` proves
`MWRootComparisonStatement` of [MWRoot](MWRoot.md). The theorem is
`mwRootComparison`. Under the hypotheses of the statement, the
simultaneous-transfer product `RootProduct.deltaII`, the Mœglin–Waldspurger
product `Weighted.mwDeltaII` and the corrected product
`Weighted.correctedDeltaII` all equal
$$\Delta_{II}=\prod_{\alpha\in\Gamma\backslash(R\setminus R_H)}
  \chi_\alpha\left(\frac{\alpha(\gamma)-1}{a_\alpha}\right),$$
the value `deltaIIOf` of [MaximalTorus](MaximalTorus.md). The type 3
correction `Weighted.typeThreeCorrection` is one, and $\Delta_{II}\ne 0$. The
character occurs with exponent $+1$.

## Sources

The formulas compared are those of

* Langlands–Shelstad, *On the definition of transfer factors*, §3.3
  Definition, PDF p. 24 (`langlands-shelstad-1987-definition-transfer-factors`,
  SHA-256 `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`);
* Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
  I.2.2, pp. 32–33 (PDF pp. 60–61), cases (a)–(d) and the product defining
  $\Delta_{II}$ (`moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
  `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`);
* Waldspurger, *Errata*, 3 November 2009, §2, pp. 1–2, the division by two
  in case (c) (`waldspurger-2009-errata-pondere-tordu`, SHA-256
  `a5916708894940f736f7d72b021edac23a0c3e2a255d3c2decc5fcd2924fb2d3`).

The proof is a direct comparison of these definitions as formalized in the
Library; it follows no proof in the sources.

## The two term conventions

* `weightedTerm_mw`: for a `RootTerm` $r$, the `Weighted.RootFactor`
  `weightedTerm r` evaluated at the root norm gives `r.value`. Unfolding
  `Weighted.RootFactor.argument` along `Weighted.restrictedRootCase` and
  `SimultaneousTransfer.rootArgument` shows that both conventions use the same
  argument in each of the four cases. That argument is nonzero by the field
  `nonzero` of `RootTerm`, so the character extended by zero
  (`extendRootCharacter`) takes the value of `r.χ` on the corresponding unit.
* `weightedTerm_prod`: multiplying over the orbits, `Weighted.mwDeltaII` of the
  terms `weightedTerm (r.term o)` at the norms `(r.term o).norm` equals
  `RootProduct.deltaII r` in $\mathbb C$.
* `weightedTerm_correction`: when `typeTwo = false`, the case is `.ordinary`
  or `.omitted`, never `.doubled`, so the correction of the term is one.

## One ordinary orbit

* `chiValue_restrict`: for $x$ in the root field $F_{+\alpha}$, evaluating the
  restricted character `rootCharacter` at $x$ equals evaluating $\chi_\alpha$ at
  $x$ viewed in $K$. Both sides vanish at zero; at a nonzero $x$ the two units
  correspond under the inclusion $F_{+\alpha}\to K$.
* `ordinaryTerm_value`: the value of `ordinaryTerm` at a root $\alpha\in R$ is
  $1$ if $s(\alpha)=1$ (case (d)) and
  $\chi_\alpha((\alpha(\gamma)-1)/a_\alpha)$ otherwise (case (a)), the second by
  `chiValue_restrict`.

## The product

Besides the data of `ordinaryProduct`, `ordinaryProduct_deltaII` assumes that
$R_H$ is Galois stable and that $s(\beta)=1\iff\beta\in R_H$ for $\beta\in R$.
It identifies `RootProduct.deltaII` with `deltaII`, defined in
[Toral](Toral.md) as the product over the orbits of $R\setminus R_H$. The orbits of $R\setminus R_H$
are then exactly the orbits $O$ of $R$ whose representative `O.out` satisfies
$s(\texttt{O.out})\ne 1$. If an orbit of $R\setminus R_H$ had its
representative in $R_H$, Galois stability would put all its members in
$R_H$; conversely, an orbit of $R$ whose representative lies outside $R_H$ is
the orbit of that representative. Both products use the same representative
`Quotient.out`. Writing the product over the orbits of $R$ as a filtered
product (`Finset.prod_filter`, `Finset.prod_subtype`) and applying
`ordinaryTerm_value` termwise, the orbits with $s(\texttt{O.out})=1$
contribute one and the remaining factors are those of `deltaII`.

## The theorem

`mwRootComparison` takes $R$ to be `rootFinset K i`, which is a Galois root set
by `rootFinset_isGaloisRootSet`, and $R_H$ to be `rootFinsetFrom K i j f`,
which is Galois stable by `rootFinsetFrom_galois` (with
`roots_baseChange_finite`). The hypothesis of the statement on $s$ is used as
given. Then:

1. `ordinaryProduct_deltaII` gives `RootProduct.deltaII = deltaIIOf`;
2. composing with `weightedTerm_prod` gives `Weighted.mwDeltaII = deltaIIOf`;
3. `weightedTerm_correction`, applied to every term (all have
   `typeTwo = false`), gives `Weighted.typeThreeCorrection = 1`;
4. `Weighted.correctedDeltaII_eq` writes the corrected product as the MW
   product divided by the correction, hence equal to `deltaIIOf`;
5. `deltaIIOf` is nonzero because it is the image of the unit
   `RootProduct.deltaII`.
