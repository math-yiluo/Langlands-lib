# Proof of the coset cancellation

`irrelevantCancellationLaws` proves `IrrelevantCancellationLaws` from the
module `Langlands.Stabilization.Local.Weighted.IrrelevantCancellationStatement`.
That statement has two conjuncts. Both come from Mœglin and Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, II.1.14(iii): the
surjectivity of the homomorphism (26), p. 256, and the coset sum (10),
p. 241. The second conjunct is reduced to (22), p. 251, in the two cases (7)
and (8) that `DetectsSupport` records. The data `IrrelevantCoset`,
`DetectsSupport` and `TransitionAt` are defined in the module
`Langlands.Stabilization.Local.Weighted.IrrelevantCancellation`.

## The lifting for (26)

Let $q\colon R\to N^\vee$ be onto, where $N^\vee$ denotes `N →* ℂˣ`. Let
$\rho\colon P\to R$ and $d\colon R\to T$ be homomorphisms, and let $M,L\le T$.
Assume $d(R)\le (M\sqcup L)\sqcup d(\ker q)$, where in the commutative
group $T$ a join of subgroups is their product, and that every $x$ with
$d(x)\in M\sqcup L$ lies in the image of $\rho$. Given $\varphi\in N^\vee$,
choose $x\in R$ with $q(x)=\varphi$. Since $T$ is commutative,
`Subgroup.mem_sup` writes $d(x)=a\,d(k)$ with $a\in M\sqcup L$ and
$k\in\ker q$. Then $d(xk^{-1})=a$, so $xk^{-1}=\rho(y)$ for some $y\in P$,
and $q(\rho(y))=q(x)\,q(k)^{-1}=\varphi$. Hence $q\circ\rho$ is onto. This is
the end of p. 256. There $(1-\hat\theta)(\rho)$ is written
$z\tau^{-1}(1-\hat\theta)(\rho'^{-1})$, and $\rho$ is replaced by $\rho\rho'$.
The factor $\rho'$ does not change the character $\chi_\rho$.

## A nontrivial character near the support

`DetectsSupport.nontrivial` shows that if `DetectsSupport L χ` holds, then for
$i$ eventually along $L$ there is $j\in J$ with $\chi_i(j)\ne1$.

* In the first case, $J$ is nontrivial and $\chi_i$ is eventually injective.
  Choose $j\ne1$ (`exists_ne`). Where $\chi_i$ is injective,
  $\chi_i(j)=1=\chi_i(1)$ would force $j=1$.
* In the second case, $N$ is a finite commutative group, $q\colon J\to N^\vee$
  is onto, and eventually $b(i)\ne1$ and $\chi_i(j)=q(j)(b(i))$ for all $j$.
  For such $i$, finite abelian duality over $\mathbb C$
  (`CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity`) gives
  $\varphi\in N^\vee$ with $\varphi(b(i))\ne1$. Choose $j$ with
  $q(j)=\varphi$. Then $\chi_i(j)=\varphi(b(i))\ne1$.

The private lemma `character_sum` shows that a character $\chi$ of the finite
group $J$ with $\chi(a)\ne1$ has $\sum_j\chi(j)=0$. Reindexing by
$j\mapsto aj$ gives $\chi(a)\sum_j\chi(j)=\sum_j\chi(j)$, and $\chi(a)\ne1$.

## Vanishing of the transitions

`sum_transitions` is the form of (22) used here. Let $\delta$ lie in
`geometricAt A L`, let `DetectsSupport L χ` hold, and let $a\in J$. Suppose
that for every $j\in J$ the distribution $\sigma_j$ satisfies `TransitionAt`
for $\delta$ with phase $i\mapsto\chi_i(ja)$. Then $\sum_j\sigma_j=0$.

Fix a test $f$. For each $j$, `TransitionAt` gives a test $g_j$ with
$\sigma_j(f)=\delta(g_j)$ and, eventually along $L$,
$\mathrm{eval}_i(g_j)=\chi_i(ja)\,\mathrm{eval}_i(f)$. So
$(\sum_j\sigma_j)(f)=\delta(\sum_jg_j)$. Since $\delta$ annihilates
`vanishing A L` (`Submodule.mem_dualAnnihilator`), it suffices that
$\mathrm{eval}_i(\sum_jg_j)=0$ eventually. The group $J$ is finite, so the
finitely many eventual equalities and the eventual nontriviality of $\chi_i$
hold together (`Filter.eventually_all`). There

$$\mathrm{eval}_i\Big(\sum_jg_j\Big)=\Big(\sum_j\chi_i(j)\Big)\chi_i(a)\,\mathrm{eval}_i(f)=0$$

by `character_sum`.

## The coset sum (10)

`IrrelevantCoset.sum_eq_zero` proves the second conjunct. Unpack
`IrrelevantCoset Y`. This gives surjections $\pi\colon P\to Z$ and
$q\colon P\to J$, a local distribution $\delta$, characters $\chi$ with
`DetectsSupport L χ`, transitions $\sigma_x$ with phase $\chi_i(q(x))$, and a
linear map $S$ with $Y(\pi(x))=S(\sigma_x)$. Choose a section $s$ of $q$, so
that $q(s(j))=j$.

Fix $z\in Z$ and $x\in P$ with $\pi(x)=z$. The phase of $\sigma_{s(j)x}$ is
$\chi_i(q(s(j)x))=\chi_i(j\,q(x))$. So `sum_transitions` with $a=q(x)$ gives
$\sum_j\sigma_{s(j)x}=0$. Applying the linear map $S$ gives
$\sum_jY(\pi(s(j))z)=0$.

Sum this over $z\in Z$ and exchange the two sums. For each $j$, left
translation by $\pi(s(j))$ permutes $Z$. Hence
$|J|\sum_zY(z)=\sum_j\sum_zY(\pi(s(j))z)=0$. The finite group $J$ is
nonempty, so $|J|\ne0$ in $\mathbb C$ and $\sum_zY(z)=0$.

The group $P$ of pairs need not be finite. Mœglin and Waldspurger instead
choose a finite set of pairs whose projections to $Z$ and to $J$ are onto with
fibres of equal size. They then show that the sum (22) is proportional to a
sum over $J$ (p. 252 in case (7) and p. 256 in case (8)). The section $s$ and
the average over $Z$ replace that choice.
