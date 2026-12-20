# Isolating components by the combined Levi pairing

`Langlands.Endoscopy.Tempered.LeviIsolationStatement` is the finite linear algebra behind the passage from a sum over components to a separate identity for each component. It is conditional on independence of the local traces and coverage of the dual labels.

Let $X$ be the finite set in the sum. For each of finitely many places $v$, let $Y_v$ be a nonempty set of tests, $I_v$ a finite set, $T_{v,i}$ complex functions on $Y_v$, and $b_{v,i}$ complex functions on $X$. These data form `LeviTests`. The function `value` at $x$ is

$$
  H_x(t)=\prod_v\sum_{i\in I_v} b_{v,i}(x)T_{v,i}(t_v).
$$

Assume each local family $(T_{v,i})_i$ is linearly independent. Let $x\mapsto q_x$ be an injection into the multiplicative complex characters of a monoid $\Lambda$. Assume `Covers`, meaning that for each $\xi\in\Lambda$ there is a tuple $(i_v)_v$ and a nonzero constant $c$ with

$$
  \prod_v b_{v,i_v}(x)=c q_x(\xi) \qquad (x\in X).
$$

Then the $H_x$ are linearly independent as functions on $\prod_v Y_v$. In particular, a relation with coefficients independent of the archimedean test determines those coefficients even if the tests used in the relation are restricted to pure tensors.

## Relation to the restricted comparison

In Arthur's argument for Lemma 6.4.1 the archimedean terms agree by the minimal parabolic case. He uses the surjectivity in Proposition 6.3.1(iii)(a) to vary the resulting function of the component. In a description by a torsor for the Levi component group, one takes $\Lambda$ to be its dual and $q_x$ to be evaluation at the coordinate of $x$ relative to a base point. The constant $c$ permits the factors at that base point. A realization must identify the common terms with `value`, verify trace independence on the chosen test space and produce `Covers` from the packet labels. The lemma permits restriction to a subset of the torsor and does not prescribe the range of the global sum. In the singleton case treated explicitly by Mok one can take the trivial monoid and any one tuple with nonzero label product.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, Proposition 6.3.1(iii)(a), p. 321 and Lemma 6.4.1, pp. 332–333, (6.4.3), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, Proposition 7.4.3, pp. 203–204, (7.4.7–9), `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
