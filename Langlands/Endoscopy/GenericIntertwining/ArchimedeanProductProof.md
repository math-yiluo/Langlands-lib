# Proof of the archimedean epsilon products

`archimedeanProduct` proves `ArchimedeanProductStatement` of the module
`Langlands.Endoscopy.GenericIntertwining.ArchimedeanProduct`. The statement
gives the archimedean cases of two calculations in the proof of Lemma A.6.1
of H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez and S. W. Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix A.6, pp. 154–156: Tate's identity
$\epsilon(s,\rho,\psi)\epsilon(1-s,\rho^\vee,\psi)=\det\rho(-1)$ (J. Tate,
*Number theoretic background*, 1979, §3.6, formula (3.6.8), applied to the
twists of $\rho$ by powers of the absolute value), and the identities
$\lambda(\mathbb C/\mathbb R,\psi)^2=\det\operatorname{Ind}(\mathbf 1)(-1)$ and
$\lambda(\mathbb C/\mathbb R,\psi)^4=1$. The Lean proof does not use these
general results. It computes directly with the explicit epsilon factors of
`Langlands.LocalFactor.ArchimedeanScaling`:

- a real character $\chi$ with parity $p$ has
  $\epsilon(\chi,a,c,s)=c\,\chi(a)\,|a|^{s-1}\,i^{p}$;
- a complex character $\chi$ with weight $n$ has
  $\epsilon(\chi,a,c,s)=c\,\chi(a)\,\|a\|^{2(s-1)}\,i^{|n|}$;
- the real induction of a complex character $\chi$ of weight $n$ has
  $\epsilon=c^2\operatorname{sgn}(a)\chi(a)\,|a|^{2(s-1)}\,i^{|n|+1}$.

The inverse of a character has the same parity, respectively the negated
weight, and the defining character formulas give $\chi(-1)=(-1)^p$ and
$\chi(-1)=(-1)^n$.

## Auxiliary results

- The private lemma `epsilon_cancel_scale` is the common cancellation: if
  $c^2u^{p+q}=1$, then
  $(c\,\chi\,u^p\,i^n)(c\,\chi^{-1}u^q\,i^n)=(-1)^n$.
- `realCharacter_epsilon_product`: for $c^2=|a|$, the two exponents on $|a|$
  sum to $-1$, so the scale factor is $c^2|a|^{-1}=1$ and the product is
  $(-1)^p=\chi(-1)$.
- `complexCharacter_epsilon_product`: for $c=\|a\|$, the exponents on the
  Euclidean norm sum to $-2$, so the scale factor is $c^2\|a\|^{-2}=1$. The
  product is $(-1)^{|n|}$, which equals $(-1)^n=\chi(-1)$ also for negative
  weights (private lemma `minus_one_weight`).
- `realInduced_epsilon_eq` (through the private lemma `induction_epsilon`):
  comparing the induced formula with the complex formula at the image of $a$
  in $\mathbb C$, with Haar scale $c^2$, leaves the factor
  $\operatorname{sgn}(a)\,i$. Since $\|a\|=|a|$ there (private lemma
  `norm_realToComplex`), the induced epsilon factor is $\operatorname{sgn}(a)\,i$
  times the complex one, for every inducing character and every $s$.
- `complexRealLambda_eq`: applying this to the trivial character at $s=1/2$
  evaluates `complexRealLambda` as $\operatorname{sgn}(a)\,i$.
- `complexRealLambda_sq`: since $\operatorname{sgn}(a)^2=1$ and $i^2=-1$, the
  quotient squares to $-1$.
- `realBlock_epsilon_product`: for $c^2=|a|$ and one real block $x$,
  $\epsilon(x,s)\epsilon(x^*,1-s)=\det x(-1)$. On a character block this is
  `realCharacter_epsilon_product`. On an induced block, both factors are
  rewritten with `realInduced_epsilon_eq`; the two quotients give
  $\operatorname{sgn}(a)^2i^2=-1$, and the remaining product is
  `complexCharacter_epsilon_product` at scale $c^2=|a|=\|a\|$, namely
  $\chi(-1)$. The induced determinant at $-1$ is
  $\operatorname{sgn}(-1)\chi(-1)=-\chi(-1)$.

## The theorem

The three conjuncts of `ArchimedeanProductStatement` are proved as follows.

1. Complex lists: induction on the list. The empty products are $1$, and the
   step multiplies the identity of `complexCharacter_epsilon_product` for the
   head with the induction hypothesis, using `complexEpsilon_cons`.
2. Real lists: the same induction with `realBlock_epsilon_product` and
   `realEpsilon_cons`.
3. For real $a$ and any $c>0$: `complexRealLambda_eq` gives the value
   $\operatorname{sgn}(a)\,i$, `complexRealLambda_sq` the square $-1$, its
   square the fourth power $1$, and `realInduced_epsilon_eq` the relation
   between induced and complex epsilon factors.
