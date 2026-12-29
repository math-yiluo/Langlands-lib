# Restriction in stages over a field

Let $H\xrightarrow{\kappa} L\xrightarrow{\iota}G$ be continuous group
homomorphisms, with pairs $D=(U,V)$ and $E=(X,Y)$ for $\iota$ and $\kappa$.
Thus $\iota(L)$ normalizes $U,V$ and $\kappa(H)$ normalizes $X,Y$.
Write $X'=\iota(X)$ and $Y'=\iota(Y)$. By `Pair.stages_U` and `Pair.stages_V`,
the factors of `D.stages E` are $UX'$ and $Y'V$.

In `Langlands.Parahoric.Coefficients`, `stagesRes D E hG hL` identifies
restriction first by $D$, then by $E$, with restriction by `D.stages E`.
Here $G,L$ are Hausdorff profinite groups of invertible pro-order in the
field $k$, the groups lie in one universe, and `S k G` uses carriers in the
maximum of that universe and the field universe. The result uses no
splitting hypothesis. It only needs a group with topology at $H$.
For a tower `I : Iwahori G`, `J : Iwahori I.L`, take `D = I.pair`,
`E = J.pair`, compactness of `I.L` from `I.isClosed_L` and
`hL = hG.subgroup I.L`.

## Comparison on vectors

Write $e_A$ for `avg`, using the closure of $A$. On a smooth representation
$N$ of $G$, `stages_op` proves the identity on the full carrier

$$
e_{X'}e_{Y'}e_Ue_V=e_{X'}e_Ue_{Y'}e_V=e_{UX'}e_{Y'V}.
$$

`avg_transport` identifies the inner averages on the pullback with the
averages over $X',Y'$. Since $Y'$ normalizes $U$, both $UY'$ and $Y'U$
are the join of these subgroups. Applying `avg_product` in the two orders
interchanges the middle operators. The same product lemma then combines
the two adjacent pairs. In particular the original rightmost operator is
$e_V$, and the inner restriction applies $e_Y$ before $e_X$.

`avg_res_val` computes the ambient value of an average on the first image.
`stages_project` uses naturality for the inclusion of this image and
`stages_op` to compare the two maps from $N$. Thus `stagesApp` can send a
vector in the iterated image to its underlying vector in $N$. It belongs to
the single image since each of the two successive image maps is surjective.
The same identity gives surjectivity onto the single image, and equality of
underlying vectors gives injectivity, equivariance and naturality.
`stagesRes_apply` computes this isomorphism, and `stagesRes_project` and
`stagesRes_inv_project` compute both directions on projected vectors.
None of these arguments requires idempotence of the ordered product.

## Sources and scope

* T. Crisp, E. Meir and U. Onn, *A variant of Harish-Chandra functors*,
  `crisp-meir-onn-1607-04486-v1`, SHA-256
  `4de74d03cd00c4820952da07639e97b5d0e21ed7149022e0b69ed482ea7307ac`,
  §2.1 p. 5, Definition 2.1 and Observation 2.2(2) p. 6, Definition 2.7
  and the image description following (2.9) p. 8, Theorem 2.15(7) p. 10
  and its proof p. 12. The theorem states transitivity for induction with
  complex coefficients and virtual decompositions. The restriction formula
  here is derived directly from the ordered images by the subgroup product
  argument. Only the normalization and continuity in the pairs are used.
* J.-F. Dat, *Finitude pour les représentations lisses de groupes p-adiques*,
  `dat-math-0607405-v1`, SHA-256
  `038dcd95dabd0c83a9e1ccd32e179e1f037a65dddbedf652a36cd5e803b6c49b`,
  Définition 2.1 and Proposition 2.2 p. 4, §2.5 and Corollaire 2.6 pp. 6–7.
  Dat uses a genuine decomposition and an open normal subgroup $L^\dagger$
  of the Levi such that $UL^\dagger V$ is pro-$p$. His restriction image
  has the order $e_U e_{\bar U}$, with $\bar U=V$ here. The calculation
  above needs neither that pro-$p$ condition nor a decomposed normal basis.
