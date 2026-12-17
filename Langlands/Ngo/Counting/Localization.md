# Localization of the geometric twist formula

Work over a finite field $k$ with $\ell$ prime and invertible in $k$.
`Langlands.Ngo.Counting.LocalizationStatement` is a reduction of the
geometric count on finite type schemes to the separated case. Its
hypotheses specify the comparison and localization needed of an extension
of geometric compact supports. This statement does not construct such an
extension.

## Data and hypotheses

`CompactExtension ℓ k` assigns to each finite type $k$-scheme $X$ a
bounded family $H^i(X)$ of finite dimensional $\overline{\mathbb Q}_\ell$
vector spaces, an invertible operator $F_X$ in each degree, and
contravariantly functorial pullbacks by automorphisms of $X_{\bar k}$.
Write $\Phi_X$ for the base change of the model's $q$-power Frobenius,
where $q=|k|$. For geometric automorphisms $e,d$ with
$e\circ\Phi_X=\Phi_X\circ d$, the required relation is
$F_X e^*=d^* F_X$.

* `AgreesOnSeparated` gives a linear equivalence in each degree for
  separated $X$ with `compactGroup` of $X_{\bar k}$, intertwining
  $F_X$ with `compactFrobenius` and each pullback with `compactMap`.
* `HasLocalization` supplies a long exact sequence
  $$\cdots\to H^i(U)\to H^i(X)\to H^i(Z)\to H^{i+1}(U)\to\cdots$$
  for a separated open $U$ with reduced closed complement $Z$.
  `RespectsLocalization` expresses commutation with each of the three
  kinds of maps. It is required for Frobenius and for every triple of
  geometric automorphisms respecting the inclusions.

## Conclusion

Suppose a commutative group scheme $G$ of finite type over $k$ acts on
$X$. For $p\in G(\bar k)$ let $T_p$ denote pullback by left translation
and let $\sigma$ denote geometric Frobenius on points. In every degree
the translations factor as a representation of the geometric component
group and satisfy $F_X T_p=T_{\sigma p}F_X$. For each $n>0$ the geometric
solution set is finite and

$$
\#\{x\in X(\bar k)\mid p\cdot\sigma^n(x)=x\}
=\sum_i(-1)^i\operatorname{Tr}(T_{p^{-1}}F_X^n\mid H^i(X)).
$$

## Origin of the reduction

The application is Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§8.1.6, p. 138 and the variation in extension degree after §8.1.13,
p. 140. Smooth reduction preserves geometric points and the component
quotient. For a smooth group, `EquivariantInductionStatement` reduces
the argument to the separated comparison and the displayed exact
sequence. Twisted point sets split as disjoint unions. Alternating
traces add by `LinearMap.finsum_negOnePow_smul_trace_eq_add_of_exact`
applied to the operators $T_{p^{-1}}F^n$.

For a neutral point $p$, triviality of $T_p$ on the open and closed
pieces implies $(T_p-1)^2=0$ on $H^i(X)$ by exactness. The point is
defined over a finite extension of a finite field and has finite order.
Thus $T_p$ has finite order, which forces $T_p=1$ in characteristic
zero. This explains the passage to components without a smoothness or
separatedness hypothesis on $X$.
