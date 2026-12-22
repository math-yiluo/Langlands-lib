# Proof of graded Jacobson–Morozov over a finite field

`gradedJacobsonMorozov` proves `GradedJacobsonMorozovStatement`, the bracket part of
Waldspurger, *Endoscopie et changement de caractéristique*, Lemme 2.9.1: for a finite field
\(k\) of characteristic \(p\), a connected reductive group \(G\) over \(k\) whose split rank over
an algebraic closure \(\bar k\) is at most \(N\), with `WaldspurgerGood N p`, an action of
\(\mu_m\) on \(G\), and a nonzero \(X\) in the grade \(r\) of \(\operatorname{Lie}(G)\) that some
cocharacter \(\nu\) of \(G\) contracts, there are \(H\) in grade \(0\) and \(Y\) in grade \(-r\)
with `IsSl2Triple H X Y`.

## Route

`gradedTriple_of_ad_sq_range` (module `GradedTripleProjection`) gives the graded triple from
three facts about \(X\): \((\operatorname{ad}X)^n=0\), \(n+1<p\), and
\(X\in\operatorname{range}(\operatorname{ad}X)^2\). The proof supplies them as follows.

1. **Nilpotency.** `ContractedAdNilpotence.exists_ad_pow_eq_zero_of_contracted` gives \(n\)
   with \((\operatorname{ad}X)^n=0\) and \(n+1<p\).
2. **Range.** `mem_range_ad_sq_of_baseChange`, applied with \(K=\bar k\) and the connected
   reductive base change `IsConnectedReductive.baseChange_toAlgebraicClosure`, gives
   \(X\in\operatorname{range}(\operatorname{ad}X)^2\), using \(n<p\).

The group \(G\) is locally of finite type over \(k\) because it is smooth.

## `mem_range_ad_sq_of_baseChange`

Let \(K/k\) be a separably closed extension such that \(G_K\) is connected reductive of split
rank at most \(N\), with `WaldspurgerGood N (ringChar k)`, and let \(X\) be contracted by a
cocharacter \(\nu\) with \((\operatorname{ad}X)^n=0\) for some \(n<\operatorname{char}k\). Then
\(X\in\operatorname{range}(\operatorname{ad}X)^2\).

- `ContractedAdNilpotence.exists_rootDatum_of_baseChange` gives a split maximal torus
  \(i:T\to G_K\) with a reduced root datum \(P\) of \((G_K,T)\) indexed by a finite type, whose
  character lattice is free of rank at most \(N\), such that the image of \(X\) in
  \(\operatorname{Lie}(G_K)\) lies in the sum of the root spaces.
- This image is `AdBaseChange.baseChangeVector K X`
  (`AdBaseChange.baseChangeVector_eq_kernelFieldExtension`), and its adjoint map satisfies
  \((\operatorname{ad}X_K)^n=0\) (`AdBaseChange.ad_baseChangeVector_pow_eq_zero`).
- The characteristics of \(k\) and \(K\) agree (`Algebra.ringChar_eq`), so no coroot square
  length of \(P\) vanishes in \(K\)
  (`WaldspurgerCorootLength.intCast_corootForm_coroot_ne_zero`).
- `SplitKillingForm.mem_range_ad_sq` then gives
  \(X_K\in\operatorname{range}(\operatorname{ad}X_K)^2\), through the nondegenerate Killing
  form of the central quotient of \(\operatorname{Lie}(G_K)\).
- `AdBaseChange.mem_range_ad_pow_of_baseChangeVector` descends this to
  \(X\in\operatorname{range}(\operatorname{ad}X)^2\).
