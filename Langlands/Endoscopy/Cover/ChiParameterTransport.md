# The Weil cochains of a cover datum as cochains of Langlands–Shelstad §2.5

`Langlands.Endoscopy.Cover.ChiParameterTransport` rewrites the cochains of
`Langlands.Endoscopy.Cover.ChiParameter` (Kaletha, *On L-embeddings and double covers of tori
over local fields*, Lemma 3.4.4 and Definition 3.4.5) as the cochains of Langlands–Shelstad,
*On the definition of transfer factors*, §§2.4–2.5, in the general form of
`TransferFactor.ChiCochainCoboundary`. The classical results about those cochains then apply
to a cover datum.

## The auxiliary lattice

The classical cochains are indexed by a finite subset of a Galois lattice that is stable under
the Galois action and under negation. The signed set $R$ of a cover datum $D$ is not a subset
of a lattice, and different indices may have the same label, possibly zero. So $R$ is embedded
in the auxiliary lattice `Aux D` $=X\oplus\mathbb Z^R$, where $X$ is the character lattice of
$T_K$:

- `permRep` is the permutation representation on $\mathbb Z^R$, and `auxRep` is the product of
  the Galois representation on $X$ with it;
- `emb` is $a\mapsto(\lambda_a,\,e_a-e_{-a})$, with $\lambda_a$ the label. It is injective
  (`emb_injective`), odd (`emb_neg`) and equivariant (`auxRep_emb`). Moreover
  `emb_eq_neg_iff`: $\iota a=-\iota b$ exactly when $a=-b$;
- `auxPairing` pairs with the cocharacters through the first factor. It is Galois invariant
  (`auxPairing_invariant`) and `tensorPoint_emb` recovers the tensor points of the labels;
- `auxRoots` is the image of `emb`. It is stable under the Galois action and negation
  (`auxRoots_galois`, `auxRoots_neg`);
- `gaugePred` turns a gauge into a predicate on the lattice. `gaugePred_emb` and
  `gaugePred_neg` show that it is again a gauge on `auxRoots`.

`prod_filter_auxRoots` reindexes filtered products over `auxRoots` as products over $R$. With
it, `gaugeChange_eq` identifies the cochain $s_{p/r}$ of `CoverDatum.gaugeChange` with
`gaugeSign`, and `titsValue_eq` identifies the Tits cocycle `CoverDatum.titsValue` with
`gaugeTwoCocycle`. These are the cochains of LS §2.4.

## Stabilizers and characters

Because `emb` is injective, equivariant and odd, `plusStabilizer_emb` and `pmStabilizer_emb`
identify the stabilizers $W_{+\iota a}$ and $W_{\pm\iota a}$ of LS §2.5 with `weilFix q a` and
`weilPairFix q a`. `weilFix_neg` gives $W_{-a}=W_a$.

`auxChi` sends $\iota a$ to the character $v\mapsto\chi_a(\operatorname{art}_{W_a}(v))$ of
$W_a$, and is $1$ off the image. Suppose `art` satisfies `IsArtinFamily`.

- `isWeilChiDatum`: for χ-data, `auxChi` satisfies `IsWeilChiDatum`. Multiplicativity, the
  inverse at $-a$ and Galois equivariance come from the corresponding clauses of
  `IsArtinFamily` and `IsCharacterFamily`. The symmetric condition comes from the clause
  `transfer` of `IsArtinFamily` together with the quadratic condition on χ-data.
- `isChiQuotientAt`: for ζ-data and each root $\alpha$ of the image, `auxChi` satisfies the
  conditions `IsChiQuotientAt` of the Library module `TransferFactor.ChiDataCochain`, under
  which the orbit cochain of LS (2.5) built from it is a 1-cocycle. Multiplicativity on
  $W_{+\alpha}$ comes from `IsArtinFamily` and `IsCharacterFamily`. For
  $g\in W_{\pm\alpha}\setminus W_{+\alpha}$ we have $\sigma_g\alpha=-\alpha$, so the Galois
  condition and the inverse at $-\alpha$ give $\zeta_\alpha(gvg^{-1})=\zeta_\alpha(v)^{-1}$ for
  $v\in W_{+\alpha}$. Triviality on $g^2$ when $\sigma_g\alpha=-\alpha$ comes from `transfer`
  and the clause `trivial` of `IsZeta` (ζ-data are trivial on $F_{\pm a}^\times$ for
  symmetric $a$). This condition is needed only at symmetric indices: when no $g$ satisfies
  $\sigma_g\alpha=-\alpha$ it is vacuous.

## Choices and cochains

For a `WeilChoice` $A$, `auxReps`, `auxTrans`, `auxV₀` and `auxV₁` carry its representatives,
transversals and the elements $v_0,v_1$ to the lattice. Off the image of `emb` the extensions
by `Function.extend` take the values $\emptyset$ and $1$.

- `isChiChoice`: these data satisfy `TransferFactor.IsChiChoice`. Each condition is the
  corresponding field of `WeilChoice`, transported by the stabilizer identifications.
- `choiceGauge_emb`: the gauge `choiceGauge` determined by these choices in LS §2.5 is the
  gauge of $A$. This is the field `positive` of `WeilChoice`.
- `product_eq`: the orbit product `WeilChoice.product` is the product over `auxReps` of
  `orbitCochain`.
- `chiParameter_eq`: the χ-data cochain `WeilChoice.chiParameter` in a gauge $p$ is
  `chiCochain` for the gauge `gaugePred D p`. Here `gaugeChange_eq` and `choiceGauge_emb`
  identify $s_{p/p_A}$ with the sign factor of `chiCochain`.

All identities are equalities of characters of the cocharacter lattice under
`AnalyticDual.character`, which is the identity map.
