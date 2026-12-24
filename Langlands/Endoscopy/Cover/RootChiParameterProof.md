# Proof of the comparison of root χ-data cochains

`rootChiParameter` proves `RootChiParameterStatement` of `Langlands.Endoscopy.Cover.RootChiParameter`.
For each maximal torus with split pairing `P`, base `b`, Weil group `q` and reciprocity family
`art` satisfying `IsArtinFamily`, the theorem `RootChiParameter.rootChiFormulas` proves all
components of `RootChiFormulas q art (CoverDatum.ofRoots hG hi hT) P b`. The sources are
Langlands–Shelstad, *On the definition of transfer factors*, §§2.5–2.6, and Kaletha, *On
L-embeddings and double covers of tori over local fields*, Lemma 3.4.4 and Definition 3.4.5.

## Identifications on the cover datum of roots

The signed set of `CoverDatum.ofRoots` is the subtype of `rootFinset K i`. Its Galois action and
negation are those of the character lattice. So each stabilizer and field of the cover datum is
the classical object for the underlying character, and each identification is proved by
`Subtype.ext_iff`:

- `weilFix_ofRoots`: `weilFix q a` is `plusStabilizer` of `a`, the group $W_{+\alpha}$;
- `weilPairFix_ofRoots`: `weilPairFix q a` is `pmStabilizer` of `a`, the group $W_{\pm\alpha}$;
- `fieldUnits_ofRoots` and `pairUnits_ofRoots`: the unit groups are `rootFieldUnits` and
  `pmRootFieldUnits`, that is $F_\alpha^\times$ and $F_{\pm\alpha}^\times$;
- `isNorm_ofRoots`: `CoverDatum.IsNorm` agrees with `TransferFactor.IsRootNorm`;
- `art_mem`: the field clause of `IsArtinFamily` says that reciprocity on $W_{+\alpha}$ takes
  values in $F_\alpha^\times$.

`pairingRootFinset_eq` shows `pairingRootFinset P = rootFinset K i`, because the second
component of `IsSplitPairingOf` identifies the range of `P.root` with the root set. The first
component identifies the pairing with the lattice pairing. Rewriting by these two equalities
gives the first component of `RootChiFormulas` by `rfl`. The unique base gauge is
`CanonicalEmbedding.existsUnique_isBaseGauge`.

## Translating the choices

*From Weil choices to LS choices.* Let `A` be a `WeilChoice`. Its representatives are mapped to
characters by `Finset.map` along the subtype embedding. Its transversals and the elements $v_0$
and $v_1$ are extended to all characters by a dependent `if`, with value `∅` or `1` away from
the root set. `dite_val` evaluates these extensions at a root. The orbit, transversal, $v_0$
and pair-transversal conditions of `TransferFactor.IsChiChoice` then follow from those of `A`,
using the stabilizer identifications above. `MatchesChiChoice` holds with these data by `rfl`
and `dite_val`.

*From LS choices to Weil choices.* Given `IsChiChoice` data $(\Lambda,S,v_0,v_1)$, the
representatives of the Weil choice are `Λ.subtype (· ∈ rootFinset K i)`. Its transversals,
$v_0$ and $v_1$ are the restrictions. Its gauge is the set of the indices $\sigma_t^{-1}a$, for
$a$ a representative and $t \in S(a)$. The required property of a gauge is
`choice_flip` (LS §2.5): exactly one element of each opposite pair $\{\beta,-\beta\}$ has this
form. The proof of `choice_flip` runs as follows.

- If $\beta=\sigma_{t'}^{-1}a'$ and $-\beta=\sigma_t^{-1}a$, uniqueness of the orbit
  representative forces $a=a'$. Then $t'\,t^{-1}$ sends $a$ to $-a$, so it lies in
  $W_{\pm a}$. The two right cosets $W_{\pm a}t$ and $W_{\pm a}t'$ are therefore equal, so
  $t=t'$ by uniqueness in the transversal. This gives $\beta=-\beta$, which the cover datum
  excludes.
- If neither holds, write $\beta=\pm\sigma_w a$ and take $t\in S(a)$ in the coset of $w^{-1}$.
  Then $\sigma_t^{-1}a=\pm\sigma_w a$. The two signs agree, against the assumption, or
  $-\beta=\sigma_t^{-1}a$.

With this gauge, the field `positive` of the Weil choice holds by `Iff.rfl`. The image of the restricted representatives
under the subtype embedding is $\Lambda$, by `Finset.subtype_map` and
`Finset.filter_true_of_mem`, because $\Lambda$ lies in the root set.

## χ-data on the Weil group and the cochain

Let `χ` satisfy the χ-datum conditions on the root fields, with continuous components. Each
condition of `IsContinuousWeilChiDatum` for `weilChi q art χ` follows from one clause of
`IsArtinFamily` and the matching condition on `χ`, using `art_mem`:

- multiplicativity on $W_{+\alpha}$ from the product clause;
- the value at $-\alpha$ from $W_{+(-\alpha)}=W_{+\alpha}$;
- Galois equivariance from the conjugation clause, which moves reciprocity by $q(w)$;
- the sign condition `symmetric`: for $v$ with $\sigma_v\alpha=-\alpha$, the transfer clause
  says that reciprocity at $v^2$ lies in $F_{\pm\alpha}^\times$ and is not a norm from
  $F_\alpha^\times$. The quadratic condition on `χ` then gives $\chi_\alpha(v^2)=-1$;
- continuity by composing the continuous character with the continuous restriction of
  reciprocity to $W_{+\alpha}$.

For the base gauge `p` and matched choices, the cochain
`CoverDatum.WeilChoice.chiParameter` is a gauge factor times a product over orbits, and so is
`TransferFactor.chiCochain`. The gauge factors agree by `Finset.prod_nbij` along
`Subtype.val`. This works because the gauge of the Weil choice and `TransferFactor.choiceGauge`
contain the same roots, and the base gauge and `basePositive` select the same roots. The orbit
products agree by `Finset.prod_map`. In each factor the matched transversals and $v_0$, $v_1$
are substituted, and the stabilizer subgroups inside `orbitCochain` are rewritten by
`weilFix_ofRoots` and `weilPairFix_ofRoots`.

The final theorem `rootChiParameter` introduces the binders of the statement and applies
`rootChiFormulas`.
