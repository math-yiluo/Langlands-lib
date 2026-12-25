# Proof of the matrix correspondence for twisted endoscopic data

`Langlands.Endoscopy.TwistedTransferFactor.datumCorrespondence` proves `Langlands.Endoscopy.TwistedTransferFactor.DatumCorrespondenceStatement` ([Datum](Datum.md)). The statement gives the local dual-side conditions of Kottwitz–Shelstad (KS) §2.1 in image coordinates, in the matrix model of [Data.Basic](../Data/Basic.md). The statement has three parts, proved in turn below: the encoding of a datum by its image subgroup and twisted element, the adjustment to the fixed cocycle, and the comparison of the isomorphism tests.

Write $t$ for `L.twist`, $\hat G$ for `L.dual` and ${}^LG\subseteq \mathrm{GL}_n(\mathbb C)\times W$ for `L.group`. An element $g$ of $\hat G$ is identified with $(g,1)$. For a pair $x$ write $x=(x_1,x_2)$.

## Two identities

The private lemma `conj_twist` is the identity $s\,(tgt^{-1})\,s^{-1}=(st)\,g\,(st)^{-1}$. It has two consequences.

- `fixed_eq`: the fixed set $\{g\in\hat G: s(tgt^{-1})s^{-1}=g\}$ of KS (2.1.4b) equals the commuting locus
  \[
   S=\{g\in\hat G:(st)g=g(st)\},
  \]
  which is the set in the field `dual_eq` of `Data.EndoscopicDatum` for $\tilde s=st$.
- Condition (2.1.4a) in the form `Intertwines L C s b`, namely $s(tgt^{-1})s^{-1}=b(w)g$ for $(g,w)\in C$, is the first coordinate of the conjugation equation `conj` of the datum with $\tilde s=st$. The second coordinate of that equation holds automatically.

## Closedness in the L-group

The field `isClosed` of `Data.EndoscopicDatum` asks that $C$ be closed in ${}^LG$. Here ${}^LG$ has its subspace topology from $\mathrm{GL}_n(\mathbb C)\times W$. `IsDatumImage` does not include this condition, so the forward implication must prove it. The private lemma `closed_of_section` proves it from three hypotheses: $C\le{}^LG$, a continuous homomorphism $c:W\to\mathrm{GL}_n(\mathbb C)\times W$ with $c(w)\in C$ and $c(w)_2=w$ for all $w$, and $C\cap\hat G=S^\circ$. Here $S^\circ$ is the connected component of $1$ in $S$ for the subspace topology of $S$ (`connectedComponentIn`).

Define $f:{}^LG\to\mathrm{GL}_n(\mathbb C)$ by $f(x)=x_1\,c(x_2)_1^{-1}$.

1. The map $f$ is continuous. It is built from the coordinate projections of ${}^LG$, the map $c$, and multiplication and inversion in $\mathrm{GL}_n(\mathbb C)$.
2. Since $c(x_2)_2=x_2$, we have $(f(x),1)=x\,c(x_2)^{-1}$. This lies in ${}^LG$ because $c(x_2)\in C\le{}^LG$, so $f(x)\in\hat G$.
3. Since $c(x_2)\in C$, we get $x\in C$ if and only if $x\,c(x_2)^{-1}\in C$, that is, if and only if $f(x)\in C\cap\hat G=S^\circ$.
4. The private lemma `component_cut` uses that a connected component of a topological space is closed in it. Applied to the space $S$, and with closed sets of a subspace being traces of closed sets, this gives $S^\circ=S\cap E$ for some closed set $E\subseteq\mathrm{GL}_n(\mathbb C)$.
5. Since $f(x)$ already lies in $\hat G$, membership $x\in C$ is equivalent to the two conditions $(st)f(x)=f(x)(st)$ and $f(x)\in E$. The first set is the equalizer of two continuous maps into the Hausdorff space $\mathrm{GL}_n(\mathbb C)$. The second is the preimage under $f$ of a closed set. Hence $C$ is closed in ${}^LG$.

The argument uses the topological hypotheses of the statement and nothing more. The group $W$ carries an arbitrary topology. It is not assumed to be a topological group, Hausdorff or locally compact. Its topology enters only through the continuity of $c$, and the argument does not use that $c$ is a homomorphism. On the matrix side it uses only that $\mathrm{GL}_n(\mathbb C)$ is a Hausdorff topological group. It does not use any of the following:

- closedness of $\hat G$ in $\mathrm{GL}_n(\mathbb C)$, of ${}^LG$ in $\mathrm{GL}_n(\mathbb C)\times W$, or of $S$;
- the connectedness field of `MatrixLGroup`;
- the cocycle in (2.1.4a);
- the semisimplicity of $st$.

KS, p. 18, argue differently: they deduce that $\xi(\mathcal H)$ is closed in ${}^LG$ from its local compactness, which uses that $W_F$ and $\mathcal H$ are locally compact Hausdorff groups. The argument above instead uses relative closedness of the identity component, and so needs no such hypothesis on $W$.

## Encoding and uniqueness

Forward implication. Let $c$ be the section, $b$ the cocycle of (2.1.4a) and $C\cap\hat G=S^\circ$ as in `IsDatumImage`. These data give a datum with fields

- `group` $=C$, `s` $=st$, `cocycle` $=b$ and `split` given by $c$;
- `isClosed` from `closed_of_section`;
- `dual_eq` from the last image condition rewritten by `fixed_eq`;
- `s_mem` because $(st)t^{-1}=s\in\hat G$;
- `semisimple` from the semisimplicity of the matrix $st$;
- `isCocycle` and `cohomologous` from the conditions on $b$;
- `conj` from `conj_twist` and (2.1.4a).

Uniqueness is the private lemma `unique_data`. The fields of `Data.EndoscopicDatum` other than `group`, `s` and `cocycle` are propositions. So two data with the same group and the same $\tilde s$ are equal once their cocycles agree. Let $c$ be the section of the first datum and $w\in W$. The pair $c(w)=(c(w)_1,w)$ lies in the common group. Comparing the first coordinates of the two conjugation equations at $c(w)$ gives $b(w)\,c(w)_1=\tilde s\,c(w)_1\,\tilde s^{-1}=b'(w)\,c(w)_1$. Right cancellation then gives $b(w)=b'(w)$.

Reverse implication. Let $D$ be a datum with group $C$ and twisted element $st$. Each image condition follows from a field of $D$:

- $C\le{}^LG$ from `le`, and the section from `split`;
- $s\in\hat G$ from `s_mem`, and semisimplicity of $st$ from `semisimple`;
- (2.1.4a) for the cocycle of $D$, from the first coordinate of `conj` via `conj_twist`;
- (2.1.4b) from `dual_eq` via `fixed_eq`.

## Adjustment to the fixed cocycle

Let $D$ be a datum with cocycle $b$ and twisted element $\tilde s$. The field `cohomologous` gives $z\in Z(\hat G)$ with $b(w)=a(w)\,z\,(gz^{-1}g^{-1})$ for all $(g,w)\in{}^LG$. For $(g,w)\in C$ this gives
\[
 (z^{-1}\tilde st^{-1})\,(tgt^{-1})\,(z^{-1}\tilde st^{-1})^{-1}
 = z^{-1}(\tilde sg\tilde s^{-1})z = z^{-1}b(w)gz = z^{-1}a(w)zg = a(w)g .
\]
The last step uses that $a(w)$ lies in $Z(\hat G)\subseteq\hat G$, by the hypothesis that $a$ is a cocycle, and so commutes with $z$, which centralizes $\hat G$. Thus $z^{-1}(\tilde st^{-1})$ satisfies (2.1.4a) for $a$.

## Isomorphisms

For every $x$ one has $x(\tilde st^{-1})(tx^{-1}t^{-1})=(x\tilde sx^{-1})t^{-1}$. By right cancellation of $t^{-1}$, the condition $x(\tilde st^{-1})\hat\theta(x)^{-1}=z(\tilde s't^{-1})$ of (2.1.6) is therefore equivalent to $x\tilde sx^{-1}=z\tilde s'$ in `IsEquivalence`. The other conditions, $x\in\hat G$ and the conjugacy $xCx^{-1}=C'$ of (2.1.5), are literally the same in both predicates.

## Source

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §2.1 pp. 17–18, (2.1.1)–(2.1.6), with the discussion of the split extension, its topology and the closedness of $\xi(\mathcal H)$ on p. 18. The Lean proof follows the change of coordinates to the image. It proves closedness by the relative-component argument above rather than by local compactness.
