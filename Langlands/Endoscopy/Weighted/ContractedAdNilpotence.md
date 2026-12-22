# Nilpotence of Lie elements contracted by a cocharacter

Let $G$ be a connected reductive group over a field $k$, let
$\nu:\mathbb G_m\to G$ be a cocharacter, and let $X\ne0$ lie in
$\mathfrak g_{>0}(\nu)$ (`Geometry.Building.cocharacterPositiveLie ν`), the span of the weight
spaces of the characters $t\mapsto t^n$, $n>0$. Suppose that
$p=\operatorname{char}k$ satisfies `WaldspurgerGood N p` for a bound $N$ on the split rank
of $G$ over an algebraic closure. Then `exists_ad_pow_eq_zero_of_contracted` gives an
exponent $n$ with $(\operatorname{ad}X)^n=0$ and $n+1<p$. The field need not be finite.
The hypotheses on $k$, $G$, $N$ and $X$ are those of the graded Jacobson–Morozov statement
`GradedNilpotent.GradedJacobsonMorozovStatement`, which considers nonzero elements contracted
by some cocharacter. The condition `WaldspurgerGood` encodes $(P_N)$ of Waldspurger,
*Endoscopie et changement de caractéristique*, §1.1.

## Height grading of a pinned split group

For a split pinning `p : SplitPinning G` the Library's principal grading
(`Ngo.principalGrade p n`) puts the Lie algebra of the pinned torus in degree $0$ and each
root space in the degree of the root's height. The bracket adds degrees (`Ngo.lie_mem_principalGrade`), and the
grades span the Lie algebra (`Ngo.iSup_principalGrade`).

- `principalFiltration p m` is the sum of the grades of degree at least $m$.
  `lie_mem_principalFiltration` shows that bracketing with an element of degree $\ge1$ maps
  degree $\ge m$ into degree $\ge m+1$. Let $h$ be `Ngo.coxeterBound p.base`, one plus the
  largest root height. The filtration of degree $-(h-1)$ is everything
  (`principalFiltration_eq_top`). That of degree $h$ is zero (`principalFiltration_eq_bot`).
- Hence an element of degree $\ge1$ satisfies $(\operatorname{ad}X)^{2(h-1)+1}=0$
  (`ad_pow_eq_zero_of_mem_principalFiltration`), by `ad_pow_mem_principalFiltration`.
- `height_pos_of_root'_pos`: a root positive on a coweight that is nonnegative on every simple
  root has positive height. The root is a nonnegative or nonpositive integral combination of
  simple roots, and only the first kind can pair positively with such a coweight.
- `cocharacterPositiveLie_le_principalFiltration`: for such a dominant cocharacter `lam` of the
  pinned torus, $\mathfrak g_{>0}(\lambda)$ lies in degree $\ge1$. The proof writes
  $\mathfrak g_{>0}(\lambda)$ as the sum of the weight spaces of the characters positive on
  $\lambda$ (`iSup_nat_succ_weightSpace_cocharacter`). A nonzero weight space of a nonzero
  character is a root space, which lies in the grade of its height
  (`Ngo.rootWeightSpace_le_principalGrade`).

## The Coxeter clause in coordinates

The last clause of `WaldspurgerGood` concerns root data on coordinate lattices
`Fin n → ℤ`. `three_mul_coxeterBound_lt` transports a finite reduced root datum whose weight
lattice is free of rank $n\le N$ to those coordinates. It uses Mathlib's `RootPairing.map`
along an enumeration of the roots, the given lattice isomorphism and its dual. `mapEquiv` is
the resulting equivalence of root pairings, and `isReduced_map` shows that the transport is
still reduced. Then it reads off $3(h-1)<p$ for every base, since `Ngo.coxeterBound_map`
shows that the Coxeter bound does not change under transport.

## Separably closed fields

`exists_ad_pow_eq_zero_of_isSepClosed` proves the statement over a separably closed field $K$
for any $p$ with `WaldspurgerGood N p` and split rank at most $N$.

1. `exists_maximalSplitTorus_through_cocharacter` gives a maximal split torus $A$ through which
   $\nu$ factors as $\lambda$. Over $K$ it is a maximal torus
   (`toriAreSplit_of_isSepClosed`). `rootDatumExistence` gives its reduced root datum.
2. The base is the face base of $\lambda$ (`RootDatumCoweightFace.coweightFace`), for which
   $\lambda$ is dominant (`RootDatumFaceHeight.face_dominant`). The split pinning uses the root
   lines of `splitRootLieLine`. So $X$ has degree $\ge1$.
3. As $X\ne0$, the filtration of degree $1$ is nonzero, so $h-1\ge1$. The character lattice of
   $A$ is free of rank at most the split rank, so $3(h-1)<p$. The exponent $2(h-1)+1$ then
   satisfies $2(h-1)+2<p$. When $h-1=1$ this also uses that $p$ is prime, the first clause of
   `WaldspurgerGood`, so that $p\ne4$.

`exists_maximalTorus_mem_iSup_roots` records the first step for later use. It gives a maximal
split torus $a:A\to G$, which is a maximal torus, and a cocharacter $\lambda$ of $A$ with
$\lambda\gg a=\nu$, such that $X$ lies in the sum of the root spaces of the roots positive on
$\lambda$ (`iSup_pos_weightSpace_eq_iSup_roots`).

`exists_rootDatum_mem_iSup_rootWeightSpace` adds a root datum to this torus. Given a bound
$N$ on the split rank of $G$, it gives a split maximal torus $i:T\to G$ and a finite reduced
root datum `P` of $i$ (`IsRootDatumOf i P`). The character lattice of $T$ is free and finite
over $\mathbb Z$, of rank at most $N$, and $X$ lies in the sum of the root spaces
`weightSpace i (P.root r)`.

- The torus and $\lambda$ come from `exists_maximalTorus_mem_iSup_roots`, and the datum from
  `rootDatumExistence`.
- A split torus is isomorphic to a standard split torus on an index type $I$, so its
  character lattice is isomorphic to $\mathbb Z^{I}$ (`splitTorus.characterLatticeEquiv`),
  hence free and finite of rank $|I|$. This rank is at most the split rank
  (`IsSplitSubtorus.card_le_splitRank`), hence at most $N$.
- The datum's roots are the roots of the torus. So every root positive on $\lambda$ is some
  `P.root r`, and the sum over the roots positive on $\lambda$ lies in the sum over all
  `P.root r`.

## Descent from an extension field

Extension of scalars of tangent vectors, $\varphi$ = `(Lie.kernelFieldExtension G).toAdditive`,
is injective (`Lie.kernelFieldExtension_injective`).

- `kernelFieldExtension_lie`: $\varphi$ preserves brackets, by
  `Lie.kernelBaseChangeLinearEquiv_lie` and `Lie.lieKernelMapLinear_lie`.
- `kernelFieldExtension_ad_pow_apply`:
  $\varphi((\operatorname{ad}X)^n y)=(\operatorname{ad}\varphi X)^n\varphi y$, by induction on
  $n$. So `ad_pow_eq_zero_of_kernelFieldExtension` gives $(\operatorname{ad}X)^n=0$ from
  $(\operatorname{ad}\varphi X)^n=0$.
- `kernelFieldExtension_mem_cocharacterPositiveLie`: $\varphi$ maps $\mathfrak g_{>0}(\nu)$
  into $\mathfrak g_{>0}$ of the base-changed cocharacter `Dynamic.baseChangeCocharacter`. A
  weight vector of $t\mapsto t^{n+1}$ extends to a weight vector of the pulled-back character
  (`weightSpace_baseChange_mem`). Restricting along the identification of the base change of
  $\mathbb G_m$ (`weightSpace_le_comp`) gives the character $t\mapsto t^{n+1}$ over $K$, since
  base change keeps the exponent of an endomorphism of $\mathbb G_m$
  (`gmEndEquiv_baseChange`).

`exists_ad_pow_eq_zero_of_baseChange` combines these with the separably closed case for any
extension $K/k$ with $K$ separably closed, given that $G_K$ is connected reductive and the split
rank bound over $K$. `exists_ad_pow_eq_zero_of_contracted` takes $K$ to be the algebraic
closure. There `IsConnectedReductive.baseChange_toAlgebraicClosure` provides the hypothesis on
$G_K$, and $p=$ `ringChar k`.

`exists_rootDatum_of_baseChange` states the root-datum form of the separably closed case for
$\varphi X$. Let $K/k$ be an extension with $K$ separably closed, $G_K$ connected reductive,
and $N$ a bound on the split rank of $G_K$. Then $\varphi X$ lies in the sum of the root
spaces of a split maximal torus of $G_K$, which has a finite reduced root datum and a free
character lattice of rank at most $N$. The proof applies
`exists_rootDatum_mem_iSup_rootWeightSpace` to $\varphi X$, which lies in $\mathfrak g_{>0}$
of the base-changed cocharacter by `kernelFieldExtension_mem_cocharacterPositiveLie`.
