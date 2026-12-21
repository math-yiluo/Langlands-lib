# Regrouping orbital integrals in one geometric class

`Langlands.Stabilization.Elliptic.adelicRegrouping` proves
[`AdelicRegroupingStatement`](AdelicRegrouping.md). Write $p$ for localization
from rational to adelic conjugacy classes in the fixed geometric class $z$.
Let $R_c$ and $O_a$ be the orbital integrals at the diagonal image of the
chosen representative of $c$ and at the chosen representative of $a$,
respectively. The proof compares the two sums one fibre of $p$ at a time.

## Comparing the integrals

The representative of $p(c)$ and the diagonal image of the representative
of $c$ have equal adelic conjugacy classes by the defining equations of the
two choices. In `orbitalValue_eq_of_conj`, write the second point of a
conjugate pair as $y=gxg^{-1}$. The convention for `twistedConj` with the
identity twist uses $g^{-1}$ as its argument to obtain $y$ from $x$.
By `CentralizerMeasuresConjugate`, the centralizer measure at $y$ is the
pushforward of that at $x$. The lemma `isCompatible_map_twistedConj`
therefore gives compatibility of the transported quotient measure with the
same ambient Haar measure and the given centralizer measure at $y$.
The centralizer is closed, so `IsCompatible.unique` identifies this quotient
measure with the chosen one. The change of variables in
`twistedOrbitalIntegral_map_conj` now gives $R_c=O_{p(c)}$. The equality
part of that lemma holds for arbitrary functions. The statement retains
integrability of the orbit functions.

## Counting and support

For each $c$, apply `CentralizerCount` to its representative $x$.
The equality $[x]=c$ identifies the fibre in
[`adelicFibre`](AdelicFibreProof.md) with $p^{-1}(p(c))$. Its equivalence
with the relative Hasse kernel of the centralizer inclusion transfers both
finiteness and the cardinality in the given real equality. Casting to
$\mathbb C$ gives

$$
  \tau_I\,|p^{-1}(p(c))|=\tau_G\,|K|.
$$

The image of the support of $R$ is contained in the finite support of $O$.
Every fibre meeting the support of $R$ is finite by the preceding argument,
so `Set.Finite.of_finite_fibers` gives finite support of $R$. The support
of $(a,\kappa)\mapsto\mathrm{obs}(a)(\kappa)e(a)O_a$ is contained in
$\operatorname{supp}(O)\times K$, also finite. Neither class type has to be
finite.

## Character average and fibre sums

For a nontrivial character $\chi$, choose $b$ with $\chi(b)\ne 1$.
Translation by $b$ permutes $K$ and multiplies the character sum by
$\chi(b)$, so the sum vanishes (`character_sum_zero`). For the trivial
character it equals $|K|$. Since $|K|$ is nonzero in $\mathbb C$ and
$\mathrm{obs}(a)$ is trivial exactly on the image of $p$, the normalized
sum equals the indicator of that image.

The lemma `sum_by_fibre` writes the rational `finsum` as a sum over its
finite support and uses `finsum_sum_filter` to group those terms by $p$.
Each filtered sum equals the `finsum` over the corresponding subtype.
After distributing the scalar factors, `regroup` proves

$$
 \tau_I\sum_{p(c)=a} R_c
   =\tau_G\left(\sum_{\kappa\in K}\mathrm{obs}(a)(\kappa)\right)e(a)O_a.
$$

For $a=p(c)$ the left side is $\tau_I |p^{-1}(a)| O_a$, and the right
side is $\tau_G |K| O_a$ since $e(a)=1$. The count gives equality without
dividing by either scalar. Outside the image, the empty sum and the
character sum both vanish, with no condition on $e(a)$. This also covers
a geometric class with no rational points.

This is the passage from (9.6.1) to (9.6.5), including (9.6.4), for a
single class in R. E. Kottwitz, *Stable trace formula: elliptic singular
terms* (1986), §9.6, pp. 394–395 (`kottwitz-1986-elliptic-singular-terms`,
SHA-256 `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`).
The obstruction criterion, the weight on the image, the centralizer count
and the finiteness of the adelic orbital support are hypotheses here.
