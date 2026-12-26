# Constructing periodic integral representatives of a Weyl action

The module proves
[`DiagramWeylPeriodicStatement`](DiagramWeylPeriodic.md) as the theorem
`diagramWeylPeriodic`. The proof combines two results on normalizers.

- [`GeometricWeylTorsionStatement`](GeometricWeylTorsion.md), proved as
  `geometricWeylTorsion` in
  [`GeometricWeylTorsionProof`](GeometricWeylTorsionProof.md), puts a positive
  power of each normalizing element in the torus.
- [`DiagramWeylCompletedStatement`](DiagramWeylCompleted.md), proved as
  `diagramWeylCompleted` in
  [`DiagramWeylCompletedProof`](DiagramWeylCompletedProof.md), gives a periodic
  representative once some Frobenius product of the normalizing point lies in
  the torus.

Write $\sigma$ for `diagramFrobenius F` and $U=t(T(K))$ for the torus image over
$K$ = `SeparableClosure F`. Let $n$ be an unramified integral point normalizing
$U$. With the convention of `UnramifiedUnitLangProof.twistedProduct`, the
Frobenius product $(n\,\sigma(n)\cdots\sigma^{l-1}(n))^{-1}$ is the twisted
product of $n^{-1}$ of length $l$.

## Auxiliary results

- `DiagramWeylPeriodicProof.smul_mem_normalizer` shows that stability under a
  group action passes from a subgroup to its normalizer.
- `DiagramWeylPeriodicProof.twistedProduct_mul_eq_pow` shows that if $g^p$ fixes $a$, the
  twisted product of $a$ of length $pk$ is the $k$-th power of the one of length
  $p$. Indeed $g^p$ fixes every twisted product of $a$ (`map_twistedProduct`),
  and the cocycle rule `twistedProduct_add` then gives the claim by induction
  on $k$.

## Proof of `diagramWeylPeriodic`

1. **A period of $n$.** The point $n$ is defined over a finite Galois
   extension $E'$ of $F$ inside the maximal unramified extension
   (`exists_finite_definedOver`). Let $p=|\mathrm{Gal}(E'/F)|$. Then
   $\sigma^p$ restricts to the identity on $E'$, so $\sigma^p n=n$
   (`smul_eq_smul_of_definedOver` with `pow_apply_eq_of_restrictNormal_pow_eq`),
   exactly as in the proof of `unramifiedUnitLang`.
2. **Galois stability.** The subgroup $U$ is stable under every
   $g\in\mathrm{Gal}(K/F)$, since $g\cdot t(x)=t(g\cdot x)$
   (`DiagramWeylCompletedProof.affinePointsTarget_smul`). Hence its normalizer
   is stable too. The point $n$ lies in the normalizer by
   `Subgroup.mem_normalizer_iff_map_conj_eq`.
3. **Torsion.** The twisted product $y$ of $n^{-1}$ of length $p$ is a product
   of Galois conjugates of $n^{-1}$, so $y$ normalizes $U$
   (`twistedProduct_mem`). By `geometricWeylTorsion`, $y^k\in U$ for some
   $k>0$.
4. **Correction.** Since $\sigma^p$ fixes $n^{-1}$, the Frobenius product of
   length $pk$ is $y^k\in U$ (`twistedProduct_mul_eq_pow`).
   `diagramWeylCompleted` with $d=pk>0$ gives the required point $c$.
