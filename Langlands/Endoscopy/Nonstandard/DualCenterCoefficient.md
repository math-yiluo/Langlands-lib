# The dual Levi center coefficient

For matched standard Levis in a nonstandard triplet, the coefficient in Mœglin–Waldspurger (MW) III.6.4 has one factor per **omitted orbit** of simple coroots. The module defines the map and coefficient in coordinates and states the comparison with [the fixed-lattice coefficient](LatticeCoefficient.md). It gives proposition targets without proving them.

## From simple coroots to the fixed center

Use the simply connected semisimple setting of MW III.6.1 and III.6.4, with corresponding positive systems. The dual groups are adjoint. The simple coroots of each original group give a basis of characters of its dual maximal torus. Evaluation on that basis gives complex unit coordinates. In this description the center of a standard dual Levi has coordinate one on its simple roots, since these generate its root lattice. The pinned action permutes the coordinates.

`Langlands.Endoscopy.Nonstandard.DualCenterData` starts with the resulting common finite set $I$ of labels for the two bases. The matching identifies the actions and the Levi subsets. A finite group $\Gamma$ acts by `act`, and `orbit` is a surjection $\pi:I\to\Omega$ with $\pi(i)=\pi(j)$ exactly when some $\gamma$ carries $i$ to $j$. Write $L$ for `levi`, a subset of $\Omega$. With $\alpha_{1,i}=\tau(\alpha_{2,i})$, `b` records the positive rational scales in

$$
j_*\alpha_{1,i}^\vee=b_{\pi(i)}\alpha_{2,i}^\vee.
$$

The input is the permutation and scaling data in these bases. A realization by root data, a choice of Galois quotient and a geometric identification with the dual centers are external to this model. In particular, matching rational lines alone would leave the sign undetermined.

Both fixed centers use the same subgroup `D.fixedCenter` of $I\to\mathbb C^\times$. Its elements satisfy $z_{\gamma i}=z_i$ and $z_i=1$ when $\pi(i)\in L$. `OrbitCoordinatesStatement D` asks for a multiplicative equivalence with $(\mathbb C^\times)^{\Omega\setminus L}$ which reads the value $z_i$ at each omitted orbit $\pi(i)$. The inverse would repeat an orbit value on its entire fibre and insert ones on the Levi. This explains `D.rank`, the number of omitted orbits, as the coordinate counterpart of $a_{M_2}$ in III.6.4.

## The map and its order

A `Clearing` $N$ gives $n>0$ and natural powers $k_u$ with $k_u=n b_u$ in $\mathbb Q$ for every orbit $u$. Each power is positive. MW clears all root scales. Only the simple scales enter these coordinates. Pullback on dual torus characters goes from side 1 to side 2 by $n j_*$. Thus `N.jHat` acts on points **from 2 to 1**, with

$$
(\widehat j_n z)_i=z_i^{k_{\pi(i)}}.
$$

The homomorphism preserves the fixed and Levi conditions because the powers are orbitwise constant and fix one. In orbit coordinates each power map is surjective over $\mathbb C^\times$ and its kernel consists of the $k_u$ distinct $k_u$-th roots of unity. This gives the rationale for `KernelStatement D N`, which asks for surjectivity, finiteness of the kernel and its order $\prod_{u\notin L} k_u$. Finiteness is explicit since `Nat.card` alone would give zero on an infinite type.

`N.coefficient` is the left side of

$$
 n^{-a_{M_2}}|\ker\widehat j_n|=\prod_{u\notin L} b_u.
$$

The right side results from canceling $n$ once per omitted orbit. `CoefficientStatement D N` requests this identity in $\mathbb Q$ and equality with the coefficient for **every** other clearing. For $L=\Omega$ the empty product gives one.

## Comparison and direction of transfer

`LatticeComparisonStatement D N ρ M` takes a `CommonAction` of the same $\Gamma$ over an `Isogeny` and a `LeviPair`. Its precise link to $D$ is the pair of numerical hypotheses

$$
 \rho.\mathrm{index}(\mathrm{univ},\mathrm{univ})=\prod_{u\in\Omega} b_u,
 \qquad \rho.\mathrm{index}(M.\mathrm{first},M.\mathrm{second})=\prod_{u\in L} b_u.
$$

Each index has the second fixed coroot lattice first and the transported first fixed lattice second, with $[A:B]=[A:A\cap B]/[B:A\cap B]$. The hypotheses would arise from invariant orbit sums in the matched bases. Their derivation is separate. Waldspurger's erratum puts the full index in the numerator and the Levi index in the denominator. The Levi factors are positive and cancel, leaving exactly the omitted product. The target equates `N.coefficient` to `ρ.coefficient M` and states that one can substitute either scalar in $s_1=c\,s_2$ for arbitrary complex values. MW VII.9.2 uses $s_1=s_{M_1}^{G_1}(\delta_1)$ and $s_2=s_{M_2}^{G_2}(j_*\delta_1)$ at a place outside $V$ with support sufficiently near the origin. The module does not assert the identity for distributions or construct the measures.

## An exchanged pair

In `DualCenterData.Swap`, `data` lets `Equiv.Perm Bool` fix `none` and permute `some false` and `some true`. `Option.isSome` labels the two orbits. The fixed label belongs to the Levi and has scale $5$. The exchanged pair forms a single omitted orbit of scale $2/3$. The fixed points are $(1,t,t)$ in that order. `three` has powers $(15,2)$ on the two orbits and `six` has powers $(30,4)$. The following evaluations are definitional in that namespace.

```lean
example (z : data.fixedCenter) (t : Bool) : (three.jHat z).val (some t) = z.val (some t) ^ 2 := rfl
example (z : data.fixedCenter) (t : Bool) : (six.jHat z).val (some t) = z.val (some t) ^ 4 := rfl
```

`OrbitCoordinatesStatement data` has one free coordinate. The cardinality clauses of `KernelStatement data three` and `KernelStatement data six` specialize to orders $2$ and $4$, since the omitted subtype contains only `true`. The product clause of `CoefficientStatement data three` gives $2/3$ and its second clause applied to `six` compares $2/3$ with $4/6$. `Swap.TestStatement` records the rank, both orders, the first coefficient and the equality of coefficients. For `LatticeComparisonStatement data three ρ M` the required full and Levi products are $10/3$ and $5$ respectively.

## Sources

* C. Mœglin and J.-L. Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.6.1 pp. 375–376 and III.6.4 p. 384, matching, dual map and normalization. `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
* Same work, vol. 2, VII.9.1–2 pp. 923–924, coroot scaling and the proposition of VII.9.2. `moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256 `d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.
* J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann. 343 (2009), p. 140, commensurable indices before Conjecture 3.7. `waldspurger-2009-twisted-weighted-fl`, SHA-256 `dd496bd6ad951eae5585496abe3d46ecff353f4ba1888c4400ac5ad39cc9a647`. Invert the printed coefficient according to his *Errata*, 3 November 2009, §1 p. 1, first display. `waldspurger-2009-errata-pondere-tordu`, SHA-256 `a5916708894940f736f7d72b021edac23a0c3e2a255d3c2decc5fcd2924fb2d3`.
