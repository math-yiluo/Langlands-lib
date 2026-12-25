# Proof of the separable recurrence for a twisted semisimple point

`Langlands.Endoscopy.Weighted.Unramified.twistRecurrence` proves
[`TwistRecurrenceStatement`](TwistRecurrence.md). Let $G$ be connected reductive over
a field $F$ of characteristic zero, let $\theta$ have finite geometric outer order,
let $s\in G(F)$ be twisted semisimple, and write $\sigma$ for the action of
`adjointAt θ s` on $G(F)$. For a matrix representation $\rho$ of $G$ of dimension $n$,
the proof constructs a monic separable $q\in F[X]$ with $q(0)\neq0$, $q(1)=0$ and
$\sum_i q_i\,\rho(\sigma^i g)=0$ for all $g\in G(F)$. Write $\bar F$ for the
algebraic closure `AlgebraicClosure F`.

The route is the one sketched on the statement's page: a positive power $\sigma^d$
acts over $\bar F$ by conjugation by a torus point, which in a weight basis
multiplies matrix entries by ratios of weights.

## Three auxiliary results on polynomials

- `separable_expand_of_eval_zero_ne`: in characteristic zero, if $r$ is separable,
  $r(0)\ne0$ and $d>0$, then $r(X^d)$ (`expand F d r`) is separable. The derivative
  of $r(X^d)$ is $r'(X^d)\cdot d\,X^{d-1}$. The factor $r'(X^d)$ is coprime to
  $r(X^d)$ because substitution preserves the coprimality of $r$ and $r'$. The
  constant $d$ is a unit. Finally $X$ does not divide $r(X^d)$, since the constant
  term is $r(0)\ne0$, so $X^{d-1}$ is coprime to $r(X^d)$ as well.
- `exists_separable_aeval_eq_zero`: for a finite set $S$ of nonzero elements of an
  algebraic extension $K/F$, with $F$ of characteristic zero, the product $r$ of the
  distinct minimal polynomials over $F$ of the elements of $S$ (all integral over
  $F$, as `Algebra.IsIntegral F K` requires) is monic, separable,
  satisfies $r(0)\neq0$, and vanishes at every element of $S$. Distinct monic
  irreducible polynomials are pairwise coprime, and each is separable because $F$
  is perfect. The constant term of each minimal polynomial is nonzero because its
  root is nonzero.
- `sum_expand_smul`: for any vectors $v_i$ in an $F$-vector space,
  $\sum_i (r(X^d))_i\,v_i=\sum_e r_e\,v_{ed}$, the sums running over the supports.
  With the linear map $L:F[X]\to V$, $L(X^i)=v_i$, the left side is $L(r(X^d))$,
  and $r(X^d)=\sum_e r_e X^{ed}$.

## A matrix recurrence

`sum_smul_eq_zero_of_conj` works over a field extension $K/F$. Let
$M_0,M_1,\dots$ be $n\times n$ matrices over $F$, and let $P,U\in GL_n(K)$
satisfy

$$
PUP^{-1}=\operatorname{diag}(\lambda_1,\dots,\lambda_n),\qquad
M_{m+1}=U M_m U^{-1}\ \text{over }K .
$$

If $r\in F[X]$ vanishes at every ratio $\lambda_a/\lambda_c$, then
$\sum_e r_e M_e=0$. Indeed $N_m=PM_mP^{-1}$ satisfies
$N_{m+1}D=DN_m$ for $D=\operatorname{diag}(\lambda)$. Hence by induction
$(N_m)_{ac}=(\lambda_a/\lambda_c)^m(N_0)_{ac}$, and the $(a,c)$ entry of
$P\bigl(\sum_e r_eM_e\bigr)P^{-1}$ is $r(\lambda_a/\lambda_c)\,(N_0)_{ac}=0$.
Conjugating back and using that $F\to K$ is injective on matrices gives the claim.

## Iterates and conjugation

- `iterate_mapEquiv_adjointAt`: the $i$-th iterate of the action of `adjointAt θ s`
  on rational points is the action of `adjointPower θ s i`.
- `geometricRationalPointHom_mapEquiv_adjointPower`: if the base change to $\bar F$
  of `adjointPower θ s d` is the inner automorphism `innerIso t` of a point
  $t\in G(\bar F)$, then the image in $G(\bar F)$ of the action on $y\in G(F)$ is
  $t\,\bar y\,t^{-1}$. This uses `baseChangeSectionHom_naturality`
  ([`IntegralModel`](../../GroupScheme/IntegralModel.md)) and `comp_innerIso_hom`
  ([`InnerAutomorphism`](../../GroupScheme/InnerAutomorphism.md)).

## The main proof

1. By `adjointPower.exists_inner`
   ([`AdjointPower`](../SimultaneousTransfer/AdjointPower.md)) there are $d>0$ and
   $t\in G(\bar F)$ such that the base change of `adjointPower θ s d` is
   `innerIso t`. By `adjointPower.semisimple`, this automorphism preserves a Borel
   pair $(B,T)$ of $G_{\bar F}$. Since `adjointAt (adjointPower θ s d) 1` is
   `adjointPower θ s d` followed by `innerIso 1 = 𝟙`, the pair is preserved by
   `innerIso t`.
2. `mem_torus_of_preserves_borelPair`
   ([`AuxiliaryProjectionTorus`](../SimultaneousTransfer/AuxiliaryProjectionTorus.md)),
   applied to the connected reductive group $G_{\bar F}$, gives $t_0\in T(\bar F)$
   with $t=j(t_0)$, where $j:T\to G_{\bar F}$ is the torus of the pair.
3. The torus $T$ over the algebraically closed field $\bar F$ is split, by
   `IsTorus.isSplitTorus_of_finiteGaloisSplitting`
   ([`SplitReflection`](../../GroupScheme/Torus/SplitReflection.md)) together with
   `torusFiniteGaloisSplitting`
   ([`FiniteGaloisSplittingProof`](../../GroupScheme/Torus/FiniteGaloisSplittingProof.md)).
   Then `MatrixRepresentation.exists_hasTorusCharacterDiagonal`
   ([`TorusCharacterDiagonalization`](../../GroupScheme/MatrixRepresentation/TorusCharacterDiagonalization.md))
   gives $Q\in GL_n(\bar F)$ and characters $\chi_1,\dots,\chi_n$ of $T$ such that
   $\rho_{\bar F}$ conjugated by $Q$ is diagonal on $T$ with these characters.
   `HasTorusCharacterDiagonal.rationalMatrix_eq_diagonal`
   ([`ParabolicOrbitWeightGap`](../../GroupScheme/MatrixRepresentation/ParabolicOrbitWeightGap.md))
   and `MatrixRepresentation.conjugate_rationalMatrix`
   ([`RationalDualConjugateIrreducibility`](../../GroupScheme/MatrixRepresentation/RationalDualConjugateIrreducibility.md))
   give $P\,\rho_{\bar F}(t)\,P^{-1}=\operatorname{diag}(\lambda_k)$ with
   $\lambda_k=\chi_k(t_0)\in\bar F^\times$, where $P$ is the matrix of $Q$.
4. Let $\tau$ be the action of `adjointPower θ s d` on $G(F)$. The matrix of
   $\rho(y)$, mapped to $\bar F$, is $\rho_{\bar F}(\bar y)$, by
   `geometricRationalPointHom_apply`
   ([`GeometricPointHom`](../../GroupScheme/Rational/GeometricPointHom.md)) and
   `MatrixRepresentation.rationalMatrix_baseChange_geometricRationalPoint`
   ([`ValuedRepresentationBaseChange`](../../GroupScheme/Rational/ValuedRepresentationBaseChange.md)).
   With the previous section this gives
   $\rho(\tau y)=\rho_{\bar F}(t)\,\rho(y)\,\rho_{\bar F}(t)^{-1}$ over $\bar F$.
5. Let $S=\{1\}\cup\{\lambda_a/\lambda_c\}$, a finite set of nonzero elements of
   $\bar F$, and let $r$ be the polynomial of `exists_separable_aeval_eq_zero`.
   Then $r(1)=0$, because $1\in S$ and $F\to\bar F$ is injective.
6. Put $q=r(X^d)$. It is monic because $r$ is monic and $d>0$
   (`Polynomial.monic_expand_iff`). It is separable by
   `separable_expand_of_eval_zero_ne`. Moreover $q(0)=r(0)\neq0$ and $q(1)=r(1)=0$.
7. For $g\in G(F)$, `sum_expand_smul` rewrites $\sum_i q_i\,\rho(\sigma^ig)$ as
   $\sum_e r_e\,\rho(\sigma^{ed}g)$. By `iterate_mapEquiv_adjointAt`,
   $\sigma^{ed}=\tau^e$. The matrices $M_m=\rho(\tau^mg)$ satisfy the hypotheses of
   `sum_smul_eq_zero_of_conj` with $K=\bar F$, $U=\rho_{\bar F}(t)$ and the
   $\lambda_k$ above, and $r$ vanishes at every $\lambda_a/\lambda_c\in S$. Hence
   the sum is zero.

The proof uses the axioms `propext`, `Classical.choice` and `Quot.sound` only.
