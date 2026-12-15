# Simple coroot orbits and the corrected coefficient in (21)

J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. **343** (2009), §3.7 p. 140 and §6.3 pp. 170–172 (`waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`), read with his *Errata*, 3 November 2009, §1 p. 1 (`waldspurger-2009-errata-pondere-tordu`, SHA-256 `a5916708894940f736f7d72b021edac23a0c3e2a255d3c2decc5fcd2924fb2d3`). The erratum inverts the definition on p. 140 and the first equality on p. 171. This module states the lattice calculation that connects these two corrections.

## Hypotheses

Use the [based data and rational isogeny](PairedRootData.md) $A,B,\psi$ with pushforward $j_*$ from 1 to 2, a `CommonAction` $\rho$ of a finite group $\Gamma$ and a [Levi pair](LatticeCoefficient.md) $M$. Write $R_i$ for the integral span of all coroots and $R_i^M$ for that of the Levi coroots on side $i$. A `SimpleCorootMatching M Ω` with finite enumerated $\Omega$ adds the following data and hypotheses.

* `e` bijects the two simple index sets. When $\gamma$ takes $i$ to $j$ in the first set it takes $e(i)$ to $e(j)$ in the second. The two actions preserve the simple sets by `CommonAction.compat`.
* `orbit` is a surjection from the first simple set onto $\Omega$, with equality of labels equivalent to translation by an element of $\Gamma$. The subset $L\subseteq\Omega$ picks out exactly the simple indices in the respective Levi sets, via `orbit` and the matching.
* The positive rational scale `b` is indexed by $\Omega$. Thus for a simple index $i$ with label $u$, the coroot condition is
  $$j_*\alpha_{1,i}^\vee=b(u)\alpha_{2,e(i)}^\vee$$
  after rationalization. This $b$ is Waldspurger's $\check b$ on simple orbits. The oriented matching is extra data. `CarriesLines` alone forgets signs.
* `SimpleCorootsSpan D S` requires that the ambient simple coroots in $S$ span the same **integral** submodule as all coroots in $S$. The four fields impose this for both full sets and both Levi sets. Together with independence from `D.base`, this gives the simple bases for the full lattices and the indicated subbases for the standard Levi lattices.

This is the lattice part of the standard Levi situation of pp. 170–172. The formulation needs neither a local field nor the prime and valuation conditions of §3.7. It does not require the coroots to span the whole rational cocharacter space.

## Two uses of an orbit

Use $[U:V]=[U:U\cap V]/[V:U\cap V]$ as in `relativeIndex`. `FixedOrbitIndexStatement` asks for

$$
 [R_2^\Gamma:j_*(R_1^\Gamma)]=\prod_{u\in\Omega}b(u),\qquad
 [(R_2^M)^\Gamma:j_*((R_1^M)^\Gamma)]=\prod_{u\in L}b(u).
$$

Both sides on the left of the equalities use `CommonAction.index`, hence `invariantCoroots` takes fixed points in the integral lattice before embedding in rational coordinates. In each permutation orbit the fixed lattice has generator the **sum** of the basis vectors. Its image under $j_*$ is $b(u)$ times the corresponding sum.

For the quotient calculation, `LeviPair.relations` is the subspace

$$
 N=\langle y-\gamma y\mid y\in Y_{2,\mathbb Q},\ \gamma\in\Gamma\rangle_{\mathbb Q}
      +\mathbb Q R_2^M.
$$

Here the action extends the inverse transpose on cocharacters. For $q:Y_{2,\mathbb Q}\to Y_{2,\mathbb Q}/N$, `LeviPair.S₁` and `LeviPair.S₂` are $q(j_*R_1)$ and $q(R_2)$. The input lattices here are integral spans **before** taking any invariants. Waldspurger works in first coordinates with $R_1,j_*^{-1}R_2$. Applying $j_*$ carries the rational relations across by equivariance and the Levi matching. Projection into a rational quotient kills precisely the intersection of the lattice with the rational relations, as on p. 170. This realization also permits fractional scales without any ambient integral containment.

`QuotientOrbitIndexStatement` asks for commensurability of these images and

$$
 [S_1:S_2]^{-1}=\prod_{u\in\Omega\setminus L} b(u).
$$

To see the origin of the product, averaging over the finite group projects onto invariants with kernel the rational differences. It preserves the rational coroot span, so using differences from the whole space introduces no further relations there. In an omitted orbit the quotient identifies all simple vectors and the **class of one vector** generates the image lattice on that orbit. Averaging sends this class to the orbit sum divided by the orbit size. These averages are independent across omitted orbits modulo the Levi span. The Levi orbits vanish. Thus there is one factor per omitted orbit, even for nontrivial actions. For $b(u)=a/d$ in positive lowest terms the two image lattices in that coordinate are $(a/d)\mathbb Z$ and $\mathbb Z$, with intersection $a\mathbb Z$. Their direct index is $d/a$.

`CorootOrbitStatement` combines the two statements and asks for

$$
 [S_1:S_2]^{-1}=\rho.\mathrm{coefficient}(M).
$$

Indeed `CommonAction.coefficient` divides the full fixed index by the Levi fixed index, cancelling the factors in $L$. The separate annihilator calculation from (20) would give $c_I/c_J=[S_1:S_2]^{-1}$ and thus yield (21). This module states the orbit identities without proving them and does not treat the annihilator calculation.

## Split rank one

`AOne.twoThirds` is the homothety by $2/3$ on the [split rank-one datum](LatticeCoefficientAOne.md). `AOne.orbitMatching` uses `action twoThirds`, `torus twoThirds`, the identity on the singleton simple set, $\Omega=\mathrm{Unit}$ and $L=\varnothing$. The positive coroot $1$ generates $\mathbb Z$, and the empty Levi sets span zero. With trivial action $N=0$. Identifying $1\otimes 1$ with $1$ gives $S_1=(2/3)\mathbb Z$ and $S_2=\mathbb Z$, so $[S_1:S_2]=3/2$. The final Lean example specializes `CorootOrbitStatement orbitMatching` as a hypothesis. Evaluating the singleton and empty products gives fixed indices $2/3$ and $1$, inverse image index $2/3$ and `value twoThirds` equal to $2/3$.
