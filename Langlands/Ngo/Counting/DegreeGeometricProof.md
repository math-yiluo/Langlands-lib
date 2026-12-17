# One geometric translation and a power of Frobenius

`Langlands.Ngo.Counting.degreeGeometric` proves `DegreeGeometricStatement`
using the point comparison `degreeTwists` and the cohomology comparison
`compactConjugacy`.

Let a commutative group scheme $G$ of finite type over a finite field
$k$ act on a separated scheme $X$ of finite type over $k$. Write $Q=\#k$,
$\sigma$ for geometric Frobenius on points and $\Phi$ for the base
change to $\bar k$ of the $Q$-power Frobenius of $X$. For a prime $\ell$
different from the characteristic, `DegreeGeometricStatement` gives
finiteness and the count
$$
 \#\{x\in X(\bar k)\mid p\cdot\sigma^n x=x\}
 = \sum_{i\in\mathbf Z}(-1)^i
   \operatorname{Tr}\left(T_{p^{-1}}^*(\Phi^*)^n
     \mid H_c^i(X_{\bar k},\overline{\mathbf Q}_\ell)\right)
$$
for every $p\in G(\bar k)$ and $n>0$. This is the individual twist used
in the extension argument of Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §8.1.11 and the paragraph after Proposition 8.1.13,
pp. 139–140. The formula there for the quotient also involves a character
and a sum over classes. Here we keep the twist fixed.

## Passing to the extension

`count_extension` treats any finite extension $E/k$ of degree $n$.
Write $G_E$ and $X_E$ for the base changes. The characteristic agrees
on $k$, $E$ and their algebraic closures, and the relevant finiteness
and separation properties pass to the pullbacks.

`DegreeTwistsStatement` supplies an identification $s:\bar E\simeq\bar k$
over $k$, the pulled-back action, a group isomorphism
$f:G_E(\bar E)\simeq G(\bar k)$ and a bijection
$r:X_E(\bar E)\simeq X(\bar k)$. Put $q=f^{-1}(p)$. For every geometric
point $y$ of $X_E$, equivariance and the Frobenius comparison give
$$
 r(q\cdot\sigma_E y)=p\cdot\sigma^n r(y).
$$
Thus `Equiv.subtypeEquiv` restricts $r$ to a bijection of the two
fixed sets. `geometricCount` over $E$ gives finiteness and expresses
the common cardinality as the alternating trace of
$T_{q^{-1}}^*\Phi_E^*$. The point $q$ is allowed to be defined over
$\bar E$.

## A simultaneous comparison on schemes

`comparison` constructs an isomorphism
$e:X_{\bar k}\simeq (X_E)_{\bar E}$ over $\operatorname{Spec}(s)$.
Pasting the two pullback squares on the extension side gives a pullback
of $X$ over $\operatorname{Spec}(\bar E)$. The other geometric scheme
is also such a pullback since $s$ fixes $k$. Uniqueness gives $e$ with
both projection identities. The two squares needed for cohomology are
$$
 e\circ T_{p^{-1}}=T_{q^{-1}}\circ e,
 \qquad e\circ\Phi^n=\Phi_E\circ e.
$$

* `translation` proves the first square on the universal point. The
  adjunction between composition and pullback sends a point to its
  composite with the projection. `relativeTranslation_apply` computes
  this point after translation. `Lie.pullAction_apply` projects the
  action over $E$ to the original action. Its two arguments agree after
  transport by $e$, by the formula for $f(q^{-1})=p^{-1}$ and the
  projection identity for $X$. Naturality of the action and the
  pullback property now give equality of the scheme morphisms.
* `frobenius` projects the second square to $X$. Since
  $\#E=Q^{[E:k]}$, the Frobenius on $X_E$ and the iterated Frobenius
  on $X$ are absolute Frobenius maps for the same exponent.
  `IsFrobenius.comp_eq_comp` gives compatibility with $X_E\to X$.
  `modelFrobenius_id` identifies the geometric base change of the
  iterate with $\Phi^n$. The projection to the geometric base agrees
  because both endomorphisms are over their respective fields.

## Transporting the trace

In each degree `CompactConjugacyStatement` gives one linear equivalence
from the compactly supported cohomology over $\bar E$ to that over
$\bar k$ intertwining both proper pullbacks. `compact_iterate` uses the
identity and composition laws of `geometricCompact` to show by induction
that $(\Phi^n)^*=(\Phi^*)^n$. Consequently this equivalence intertwines
$T_{q^{-1}}^*\Phi_E^*$ with $T_{p^{-1}}^*(\Phi^*)^n$ in that order.
`trace_product` uses `LinearMap.trace_conj'` to equate their traces.
Termwise substitution preserves the alternating sum. Finally,
`FiniteField.finrank_galoisExtension` gives the prescribed degree for
`FiniteField.galoisExtension k n` when $n>0$.

The source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
