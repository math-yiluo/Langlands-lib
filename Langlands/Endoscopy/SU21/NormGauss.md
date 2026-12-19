# Quadratic Gauss integrals along the norm

The module `Langlands.Endoscopy.SU21.NormGauss` (namespace
`Langlands.Endoscopy.SU21.NormInduction`) evaluates the Gauss integrals used
in the proof of `Langlands.Endoscopy.SU21.GammaInductionStatement`; see
`GammaInductionProof.md`. The notation follows `NormPushforward.md`: $E/F$ is
a quadratic extension of $p$-adic fields, $\eta$ is the sign of $E/F$,
$\tilde\eta$ is its extension by zero, and $|\cdot|$ is the normalized absolute
value `normalizedAbs` with residue cardinality $q$. The unitary additive
character $\psi$ is used through `ψ.complex`.

## Elementary lemmas

- `integral_indicator_eq_mul_of_add`, `integral_indicator_eq_zero_of_add`:
  suppose translation by $y$ maps $S$ onto itself and $g(x+y)=c\,g(x)$ on $S$.
  Then $\int_Sg=c\int_Sg$, so the integral vanishes when $c\neq1$. This uses
  translation invariance of the measure.
- `normalizedAbs_neg`, `normalizedAbs_div`, `normalizedAbs_add_eq_of_lt` (the
  strict ultrametric equality $|x+y|=|y|$ for $|x|<|y|$) and `add_mem_ball_iff`
  (a closed ball about $0$ is stable under translation by its own elements).
- `one_add_mem_principalUnits`: if $|v|<1$ and $|v|\le q^{-k}$, then $1+v$ lies
  in the principal units of level $k$.
- `characterExtension_mul`: $\tilde\chi(xy)=\tilde\chi(x)\tilde\chi(y)$.
- `integral_comp_mul_left`: $\int G(ay)\,dy=|a|^{-1}\int G(y)\,dy$ for $a\neq0$.
- `integrable_indicator_of_subset_ball`: a bounded measurable function is
  integrable on a measurable subset of a closed ball.
- `quadConj` is the nontrivial automorphism $w\mapsto\operatorname{Tr}(w)-w$ of
  a quadratic extension. The lemmas `quadConj_add`, `quadConj_mul`,
  `quadConj_quadConj`, `quadConj_algebraMap`, `quadConj_div_algebraMap` and
  `norm_quadConj` record that it is a field automorphism over $F$ preserving
  the norm. `algebraMap_norm_eq` gives $N(z)=z\,\bar z$ and
  `algebraMap_trace_eq` gives $\operatorname{Tr}(z)=z+\bar z$. The first comes
  from the quadratic relation $z^2=\operatorname{Tr}(z)z-N(z)$
  (`Algebra.IsQuadraticExtension.sq_eq_trace_smul_sub_norm`). The second is the
  definition of $\bar z$.
- `trace_add_norm_eq` (completing the square): for $a\in F^\times$,
  $$\operatorname{Tr}(zw)+aN(z)=aN(z+\bar w/a)-N(w)/a.$$

## Gauss integral on the base

`gauss_F`: for a sign $\eta$ ($\eta^2=1$) there are $J\in\mathbf C$ and
$R_0>0$ such that for $a\neq0$ and $\rho|a|\ge R_0$,
$$\int_{|y|\le\rho}\psi(ay)\,dy+\int_{|y|\le\rho}\tilde\eta(y)\psi(ay)\,dy
 =\tilde\eta(a)\,|a|^{-1}J.$$

*Proof.* Choose $y_0$ with $\psi(y_0)\neq1$. Let $k$ be the conductor of
$\eta$ and $R_0=q^k|y_0|$. For $R\ge R_0$ let $A$ be the shell
$R_0<|y|\le R$. Translation by $y_0$ preserves $A$. For $y\in A$ the quotient
$(y+y_0)/y=1+y_0/y$ is a principal unit of level $k$. Hence
$\tilde\eta(y+y_0)=\tilde\eta(y)$, and the integrand $g=\tilde\eta\psi$ is
multiplied by $\psi(y_0)$. The translation lemma makes $\int_Ag=0$. So
$\int_{|y|\le R}g$ is the constant $J=\int_{|y|\le R_0}g$ for $R\ge R_0$.

The first integral vanishes by the same lemma: translation by $y_0/a$
preserves the ball and multiplies $\psi(a\,\cdot)$ by $\psi(y_0)$. For the
second, substitute $x=ay$. The result is
$|a|^{-1}\tilde\eta(a)^{-1}\int_{|x|\le\rho|a|}g=\tilde\eta(a)|a|^{-1}J$, using
$\tilde\eta(a)^2=1$.

## Gauss integral along the norm

`gauss_E`: for the sign $\eta$ of $E/F$ and Haar measures $dx$ on $F$ and $dz$
on $E$, there are $c$ and $R_0>0$ with the following property. For
$a\in F^\times$, $w\in E$ and $\rho$ with $R_0\le\rho|a|$ and
$|w|_E\le\rho|a|^2$,
$$\int_{|z|_E\le\rho}\psi\big(\operatorname{Tr}(zw)+aN(z)\big)\,dz
 =c\,\tilde\eta(a)\,|a|^{-1}\,\psi\big(-N(w)/a\big).$$

*Proof.* Complete the square with `trace_add_norm_eq`. We have
$|\bar w/a|_E=|w|_E/|a|^2\le\rho$, because $|a|_E=|a|^2$ and conjugation
preserves $|\cdot|_E$. So translation by $\bar w/a$ preserves the ball and the
integral becomes $\psi(-N(w)/a)\int_{|z|_E\le\rho}\psi(aN(z))\,dz$. Since
$|z|_E=|N(z)|$, the integrand is $G\circ N$ with
$G(y)=\mathbf 1_{|y|\le\rho}\psi(ay)$. `integral_comp_norm` turns the integral
into $\tfrac r2$ times the left side of `gauss_F`. This gives the formula with
$c=\tfrac r2J$.
