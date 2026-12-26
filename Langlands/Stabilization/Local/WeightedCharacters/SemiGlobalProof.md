# Proof of semi-global splitting

`semiGlobal` proves `SemiGlobalStatement`, the invariantization of the
splitting formula in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, X.4.6, pp. 1197–1198, for any finite set of
places at once. The proof follows the calculation of X.4.6: expand the
local recursions, multiply the expansions over the places, regroup by
global Levi using the splitting of constant terms, and integrate over the
heights. It imports only `SemiGlobal` and the Gram volume lemmas of
`GMFamilySplittingMeasures`, `GMFamilyGramVolume` and
`GMFamilyCentralSlice`; the volume identity and the expansion form of the
recursion are proved in this file as private theorems.

## The relative volume identity

The first conclusion, `PlaceSpaces.product`, reduces to the identity
`relative_volume`: for subspaces $M$ and $K\le L$ of $E$,

$$
d(M,K;M+K)\cdot d\bigl(K^\perp\cap(M+K),\,K^\perp\cap L;\,K^\perp\cap(M+L)\bigr)
 = d(M,L;M+L),
$$

where $d(A,B;C)$ is `GMFamily.measureFactor`, the volume factor of
$A\oplus B\to C$. With $M=U$, $K=V_k$, $L=V_l$ and `span`, this is the
product `d (lift k) k * above k g l = d g l` for $k\le l$ and
$\mathrm{lift}\,l=g$. In the other cases both sides vanish directly from
the definitions of `d` and `above`.

The identity is derived from two facts.

* Associativity of the volume factors, `volume_assoc`:
  $d(U,W;U+W)\,d(U+W,Y;U+W+Y)=d(W,Y;W+Y)\,d(U,W+Y;U+W+Y)$. When both
  sums are direct, choose bases of $U$, $W$, $Y$. By
  `gramVolume_sum_eq_measureFactor` the Gram volume of each concatenated
  family is the volume factor times the Gram volumes of the parts, so the
  two bracketings of the concatenation of the three bases give the
  identity after cancelling the positive product of the three Gram
  volumes (`gramVolume_pos_iff`, `gramVolume_reindex`). Otherwise both
  sides vanish, by `measureFactor_ne_zero_iff`.
* Orthogonal sums have factor one, `volume_orthogonal`: if $X\le K^\perp$
  then $d(K,X;K+X)=1$, since orthonormal bases of $K$ and $X$ are mutually
  orthogonal (`gramVolume_sumElim_of_orthogonal`).

Put $X=K^\perp\cap(M+K)$ and $Y=K^\perp\cap L$, so that $K+X=M+K$,
$K+Y=L$ and $K^\perp\cap(M+L)=X+Y$. Associativity for $(M,K,Y)$ gives
$d(M,K;M+K)\,d(M+K,Y;M+L)=d(M,L;M+L)$, and associativity for $(K,X,Y)$
gives $d(M+K,Y;M+L)=d(X,Y;X+Y)$, because the factors $d(K,X;\cdot)$,
$d(K,Y;\cdot)$ and $d(K,X+Y;\cdot)$ are one.

## Recursion

`recursion_iff` shows that `CompactSystem.Recursion` and
`CompactSystem.Expansion` are equivalent for any compact system: the
expansion sum over all Levis splits into the diagonal term, which is the
orbital projection by `diag`, and the terms below the given Levi, the
others vanishing by `off`. This is VIII.1.5(1) with the diagonal term
included.

`expand_product` multiplies the local expansions. Both sides are linear
maps on the algebraic tensor product, so it suffices to compare them on
pure tensors: `evaluate_pure` turns the evaluation into a product over
the places, and `Fintype.prod_sum` distributes it over the tuples $k$ of
local Levis. The term indexed by $k$ is `localTerm`, the evaluation of
the local rows at $k$ after the tensor of local Levi maps from $l$ to
$k$; it vanishes unless $k\le l$ (`localTerm_off`).

On the global side, `split_at` fixes $k$ and sums over the intermediate
global Levis $p$. Only $p=\mathrm{lift}\,k$ has a nonzero coefficient
`d p k`. Its term equals
$\sum_l d(\mathrm{lift}\,k,k)\,\mathrm{above}(k,g,l)$ times the local
term at $k$ of `D.test g l f`: by `Splitting` and linearity of the tensor
evaluation when the coefficient is nonzero and $\mathrm{lift}\,k\le g$;
trivially when the coefficient is zero; and when $\mathrm{lift}\,k$ is
not below $g$ because then the global Levi map vanishes by `off` and
every `above k g l` vanishes, since $k\le l$ and $\mathrm{lift}\,l=g$
would force $\mathrm{lift}\,k\le g$. `PlaceSpaces.product` turns the
product of coefficients into `d g l` for $k\le l$, and for $k\not\le l$
the local term vanishes. This gives exactly the terms indexed by $k$ of
the product of the local expansions. Interchanging the two finite sums
proves the global expansion, hence `recursion`, the second conclusion.

## Integration over the heights

`integrate` interchanges a finite weighted sum with the integral when the
terms of nonzero weight are integrable; terms of zero weight are zero.
Applied to the tests, with the hypothesis expressing $J_0$ by the local
non-invariant characters, it shows that the integral of `onTests` is
$J_0$. Applied to the classes, it expresses the integral of `onClasses`
as the sum over $l$ of the weighted integrals of the local invariant
terms.

By well-founded induction on the global Levi $g$, and choosing a test
representing the given orbital class, $I_0$ equals the integral of
`onClasses`: the recursion for $I_0$ and the pointwise recursion for
`onClasses` (from `recursion`) have the same leading term after
integration, and the lower terms agree by the induction hypothesis. The
expansion of the integral then gives the third conclusion. Finally, when
every contributing constant term is a pure tensor, `evaluate_pure`
rewrites each integrand as the product of the local values, which is the
product formula at the top of p. 1198.
