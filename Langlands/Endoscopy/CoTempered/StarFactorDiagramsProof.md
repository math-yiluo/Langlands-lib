# Proof of the Jacquet diagram construction

The theorem `starFactorDiagrams` proves `StarFactorDiagramsStatement`, the conditional construction for the multiplicity induction of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Lemma C.3.1, Proposition C.4.1 and Corollary C.4.2. The proof assumes `StarDerivativeBoundStatement` and `StarSplitDerivativeStatement`. It keeps the universe parameters $u,v,w,i,g,r,o,t,z$ of the statement and uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. All auxiliary declarations of the module are private.

## The twisted comparison of one factor

For a `StarJacquetFactor` $B$ of order $k$, `StableSubspace.diagram` applied to the stable packet vectors of $L$ and $M$ (with the identity embedding of the ambient set $U$, order $k$ and scalar $\varepsilon$) gives a `TwistedJacquet` comparison. Two consequences are used.

- Its lemma `stable_above` says that the restriction of the complex extension of $F$ to the stable subspace kills the source vector after the divided power of order $k+1$. Including back into $U\to_0\mathbb C$ gives $\mathrm{div}_{k+1}(F_{\mathbb C})(\sum_a e_{s(L.label(a))})=0$ in the ambient space. This is the vanishing hypothesis of `StarDerivativeBoundStatement`.
- Its lemmas `read_top`, `stable_top` and `read_finish` give $\sum_a D(L.label(a))=\varepsilon\cdot M.packetVector(0)$, where $D$ is the divided coefficient `coeff F k src tgt`. This is the stable equality up to scalar required by `StarSplitDerivativeStatement`.

## Diagrams from valid factors

A factor is valid (`StarJacquetFactor.Valid`) if $\varepsilon=1$ and `StableDerivative` holds for $D$ with scalar one. For a valid factor, `ScalarDatum` is formed from $P,Q,L,M,D$ and the selected occurrences with scalar one. Since $\varepsilon=1$, the top identity of the factor holds with scalar one, and `StableSubspace.diagram` gives a second comparison with scalar one. Then `TwistedJacquet.side` turns this into a `StableSide` of the scalar datum, and `side_finish` identifies its final vector with the stable packet vector of $M$.

Now let $T$ be a `StarJacquetTransfer` from two valid factors $n,m$, with $P$-characters linearly independent and with the component and determinant-twist data for a full even orthogonal $P$. Then $T$ gives a `JacquetDiagram` with the two scalar data and the two stable sides just built. Its ambient space is $U\to_0\mathbb C$ with operator $F_{\mathbb C}$, input $p\mapsto e_{s(p)}$ and output the restriction along $a$. The bilinear transfer and its compatibility are those of $T$. The derivative identity on one label is `project_divided`. The source identity follows from the `source` field of $T$ after `SourceTests.eq_packet` rewrites the value as the packet vector weighted by the characters at the class of $x$. The target identity is the `target` field of $T$, after `side_finish` is used for both factors.

## Normalization by strong induction on the order

Let $Z$ be a family in which every factor of order greater than one satisfies `Step Z`. That every factor $A\in Z$ is valid is proved by strong induction on the order $k$ of $A$.

If $k\le1$, the divided powers have factorial one. The lemmas `positive_sign` and `stable_small` of the twisted comparison, together with the assumed sign $\varepsilon=\pm1$, give $\varepsilon=1$ and `StableDerivative` with scalar one.

If $k>1$, the `Step` data give a cuspidal induction partner $G$ for $F$ and a multiplicity-free source. With the vanishing above, the second conclusion of `StarDerivativeBoundStatement` gives the bound $\sum_a(F^k e_{s(L.label(a))})(q)\le k!$ at every $q\in U$. The statement `StarSplitDerivativeStatement` then needs nonemptiness of the selected set, the injective source pairing, the multiplicity-free target and its chosen occurrence, this bound and the stable equality up to scalar. It remains to show that for each $x$ with exactly one nonzero selected entry, the sum of the $D(L.label(a))$ weighted by the source characters at the class of $x$ equals a target packet vector.

The split field of `Step` gives such an $x$ a class $y$ of the same determinant parity, factors $n,m\in Z$ and an ordinary transfer from them. The factor $n$ has order one and $m$ has order $k-1$, since the two orders add up to $k$. Both are valid by the induction hypothesis. The diagram of the previous section therefore gives a `SplitComparison` (`JacquetDiagram.comparison`) with scalars one. So on the tests supported at $y$, the weighted value of $D$ at the class of $x$ equals the target characters weighted at the class of $y$.

Linear independence of the target characters reduces the required vector equality to an equality of character values at every test $f$. If the target group is not full even orthogonal, every test is supported, and the comparison applies directly. Otherwise the `TwistComparison` of `Step` supplies component tests and determinant twists. The test $f$ is split as $f_1+f_2$, with $f_1$ on the component of the determinant of $y$ and $f_2$ on the complementary component. The two determinant twist actions make both sides vanish at $f_2$; for the source side this uses the parity equality between $x$ and $y$. The comparison applies at $f_1$. Then `StarSplitDerivativeStatement` gives validity of $A$.

## The recursive family

The set of scalar data of the factors in $Z$, each with its proof of validity, satisfies `ScalarDatum.Recursion`. Its independence and component conditions at order greater than one come from the independent and twist fields of `Step`. For the split condition at a factor of order greater than one, choose a selected occurrence $j$. Then the unit vector at $j$ has exactly one nonzero selected entry. The split field of `Step` gives two factors of $Z$ and an ordinary transfer, and by validity of all factors the `JacquetDiagram` construction gives the required `SplitComparison`.

Finally, an outer ordinary transfer from any two factors $n,m\in Z$ gives a `JacquetDiagram` between their scalar data by the construction of the second section, using validity of $n$ and $m$ and the assumed source independence and component data. No restriction on the orders of $n$ and $m$ is needed.
