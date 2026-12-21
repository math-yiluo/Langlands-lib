# The ordinary root product in two transfer conventions

`MWRootComparisonStatement` compares the explicit root contribution to
transfer for the identity twist. It uses `deltaIIOf` from
[MaximalTorus](MaximalTorus.md), `RootProduct.deltaII` from
[Bifactor](../SimultaneousTransfer/Bifactor.md) and both products in
[RootFactor](../Weighted/RootFactor.md). It states their agreement and
nonvanishing. It makes no assertion about the implicit cohomological
pairing of the bifactor or the discriminant.

## From a root to a character of its field

Let $K/F$ be Galois, $\Gamma=\operatorname{Gal}(K/F)$, and $R$ a finite
Galois root set on a lattice $X$ with representation $\rho$. For $\alpha\in R$,
`rootAction` is the action through $\rho$, and `rootField` is
$$F_{+\alpha}=K^{\{\sigma\in\Gamma\mid\sigma\alpha=\alpha\}}.$$
`mem_rootField_iff` gives this fixed point test. In `rootField_finite`, the
stabilizer has finite index by the orbit–stabilizer equivalence, as its
orbit lies in $R$. The group fixing the intermediate field contains that
stabilizer, so it has finite index too. Being closed, it is open. The
infinite Galois correspondence therefore gives a finite extension of $F$.
This also allows the use of an algebraic closure in characteristic zero.

By equivariance, $a_\alpha$ and $\alpha(\gamma)$ for rational $\gamma$ are
units fixed by the stabilizer (`rootDatum_mem`, `rootValue_mem`). `rootUnit`
puts them in $F_{+\alpha}^\times$. `rootCharacter` restricts the given
$\chi_\alpha$ to a multiplicative character of this group. Preservation of
one follows by cancellation. The construction needs only the algebraic part
of the character conditions. `extendRootCharacter` extends a character by
zero on the field, with multiplicativity verified separately when one
argument vanishes.

## The product and the comparison statement

For each Galois orbit in $R$, `ordinaryProduct` takes the representative
`Quotient.out`. It belongs to $R$ by Galois stability
(`out_mem_of_mem_orbits`). `ordinaryTerm` forms a `RootTerm` over the root
field above, with `typeTwo = false`, $z=\alpha(\gamma)$, $a=a_\alpha$ and
dual norm value $s(\alpha)$. For a root datum $P$ and a point $s_T$ of the
dual torus, `dualRootValue P sT` provides this function. By injectivity of
the root indexing, `dualRootValue_root` gives
$s(\alpha)=s_T(\alpha^\vee)$, since the dual root is the coroot and the
twist is trivial. The argument in the two cases is
$$
 \begin{cases}
 (z-1)/a & s(\alpha)\ne 1 \quad\text{(a)},\\
 1 & s(\alpha)=1 \quad\text{(d)}.
 \end{cases}
$$
In case (a), regularity gives $z\ne 1$, so both cases define units.
`weightedTerm` converts the same `RootTerm` to a `Weighted.RootFactor`
using its case flag, dual norm value, $a$-datum and extended character.
Only case (c) would change $z+1$ to $(z+1)/2$ and contribute $\chi(2)$
to the correction. This case cannot occur here.

In the statement $i:T\to G$ is a maximal torus of a connected reductive
group, split over $K$. The maps $j:T_H\to H$ and $f:T_H\to T$ may be any
maps of the indicated group schemes, and $\gamma=f(\gamma_H)$ for
$\gamma_H\in T_H(F)$. The comparison takes $R$ to be the actual roots of
$i_K$ and $R_H$ the subset whose pullback along $f_K$ is a root of $j_K$.
It applies to **every** function $s$ for which
$s(\alpha)=1\iff\alpha\in R_H$ on $R$. This is the endoscopic root
criterion of cases (a) and (d). It is a hypothesis on the dual values.
The statement does not construct a dual embedding or prove that criterion.
It requires $a$-data, $\chi$-data and $\alpha(\gamma)\ne 1$ on $R$.
With these inputs it asserts that the simultaneous-transfer product and
the two weighted products all equal
$$
 \Delta_{II}=\prod_{\alpha\in\Gamma\backslash(R\setminus R_H)}
 \chi_\alpha\left(\frac{\alpha(\gamma)-1}{a_\alpha}\right)\ne 0,
$$
and the type 3 correction is one. The statement uses the original
character, with no inversion of the explicit product.

## Sources

* Langlands–Shelstad, *On the definition of transfer factors*, §2.5 (i)–(iii)
  and §3.3 Definition, PDF pp. 16 and 24,
  `langlands-shelstad-1987-definition-transfer-factors`, SHA-256
  `ddfa14d0ec1b2acb75b1d27b96f50da9436351c9141937f6106774d9db38bea1`.
* Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
  I.2.2, pp. 32–33, cases (a)–(d) and the product defining $\Delta_{II}$,
  `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256
  `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
* Waldspurger, *Errata*, 3 November 2009, §2, pp. 1–2, proposed replacement
  for (4.3.4), `waldspurger-2009-errata-pondere-tordu`, SHA-256
  `a5916708894940f736f7d72b021edac23a0c3e2a255d3c2decc5fcd2924fb2d3`.
