# Single-root stages of the framed tame field

This module collects the valuation computations on the tame field of a
`TameFrame` (see [FieldComparison](FieldComparison.md) and
[TameGrading](TameGrading.md)) that the proof of `TameGradingStatement` in
[TameGradingProof](TameGradingProof.md) uses. Throughout, $F$ is a
nonarchimedean local field with separable closure $\Omega$, $U$ is the
maximal unramified extension `inertiaFixedField F`, and
$\nu$ is `LocalField.algebraicExtensionAddValuation F (SeparableClosure F)`,
the additive valuation of $\Omega$ normalized by $\nu(\pi)=1$ for a
uniformizer $\pi$ of $F$. For a frame `B : TameFrame A` and a tame index
$e$ (a positive integer prime to $p=\operatorname{char}k$), $\pi_e$ is
`B.root e`, a chosen $e$-th root of $\pi$.

The arguments are the standard ones for a totally tamely ramified extension
$U(\pi_e)/U$ obtained by adjoining a root of an Eisenstein polynomial
$X^e-\pi$ (compare Serre, *Local Fields*, Chapter I, §6). Linear independence of $1,\pi_e,\dots,\pi_e^{e-1}$ over $U$ is deduced
from the values of the terms rather than from irreducibility of $X^e-\pi$.

## Valuation facts

- `mem_sepClosureIntegers_iff_addValuation`: $x$ lies in
  `sepClosureIntegers F` iff $0\le\nu(x)$;
  `mem_fixedFieldIntegers_iff_addValuation` is the same statement for $U$.
- `residue_eq_zero_iff_addValuation`: an integer of $\Omega$ has zero
  residue iff $0<\nu(x)$.
  Both translate the multiplicative `sepClosureValuation F` through
  `LocalField.negativeLogValue` and `LocalField.negativeLogValue_le_iff`.
- `exists_int_addValuation_of_mem_inertiaFixedField`: every nonzero
  $x\in U$ has $\nu(x)\in\mathbb Z$. The Library theorem
  `fixedFieldValuesFromBase` gives $a\in F$ with the same spectral norm as
  $x$, so $\nu(x)=\nu(a)$, and `algebraicExtensionAddValuation_base_unit`
  says that $\nu(a)$ is the integer order of $a$.
- `addValuation_zpow`: $\nu(x^n)=n\,\nu(x)$ for $n\in\mathbb Z$ when
  $\nu(x)$ is finite.
- `nonneg_addValuation_div_iff`, `pos_addValuation_div_iff`: if
  $\nu(p)=s$ is finite then $0\le\nu(a/p)\iff s\le\nu(a)$ and
  $0<\nu(a/p)\iff s<\nu(a)$.
- `eq_of_add_div_eq`: if $n+i/e=m+j/e$ with $n,m\in\mathbb Z$ and
  $0\le i,j<e$, then $n=m$ and $i=j$.

## The chosen roots

[TameRootNonzero](TameRootNonzero.md) gives `FieldFrame.uniformizer_ne_zero`
and `TameFrame.root_ne_zero`.

- `FieldFrame.addValuation_uniformizer`: $\nu(\pi)=1$, from
  `A.ord_uniformizer` and `algebraicExtensionAddValuation_base_of_ord_eq`.
- `TameFrame.addValuation_root`: $\nu(\pi_e)=1/e$, since $\pi_e^e=\pi$.
- `TameFrame.root_mem_adjoin_of_dvd`: for $e\mid m$,
  $\pi_e=\pi_m^{m/e}\in U(\pi_m)$ by the compatibility law of the frame.
- `TameFrame.exists_mem_adjoin_root`: every element of `B.tameField` lies
  in some $U(\pi_e)$. The fields $U(\pi_e)$, viewed over $F$, form a
  directed family (the product of two tame indices is tame because $p$ is
  prime), their supremum contains $U$ and every $\pi_e$, and the supremum of
  a directed family of intermediate fields is its union
  (`IntermediateField.coe_iSup_of_directed`).
- `TameFrame.exists_sum_of_mem_adjoin_root`: every $x\in U(\pi_e)$ is
  $\sum_{i<e}c_i\pi_e^i$ with $c_i\in U$. Since $\pi_e$ is a root of the
  monic $g=X^e-\pi$ over $U$, $U(\pi_e)=U[\pi_e]$; writing $x=f(\pi_e)$, the
  remainder of $f$ modulo $g$ has degree less than $e$ and the same value at
  $\pi_e$.

## Leading terms

- `TameFrame.exists_leading_sum`: if some $c_i\ne0$ ($i<e$, $c_i\in U$),
  the nonzero terms $c_i\pi_e^i$ have the values $n_i+i/e$ with
  $n_i\in\mathbb Z$, pairwise distinct by `eq_of_add_div_eq`. For the term
  $c_j\pi_e^j$ of least value, $\nu$ of the sum equals $n_j+j/e$, and the
  sum minus this term has strictly larger value (strict ultrametric
  inequality, `AddValuation.map_lt_sum` and
  `AddValuation.map_add_eq_of_lt_left`).
- `TameFrame.coeff_eq_zero_of_sum_eq_zero`: hence
  $\sum_{i<e}c_i\pi_e^i=0$ forces all $c_i=0$.
- `TameFrame.exists_leading`: a nonzero $x$ in `B.tameField` has a leading
  term $c\,\pi_e^j$ with $c\in U$, $\nu(c)=n\in\mathbb Z$, $j<e$,
  $\nu(x)=n+j/e$ and $\nu(x-c\pi_e^j)>\nu(x)$.
- `TameFrame.exists_rat_addValuation`: every nonzero $x$ in
  `B.tameField` has $\nu(x)=q\in\mathbb Q$ with $p\nmid$ the denominator of
  $q$; take $q=(ne+j)/e$, whose reduced denominator divides $e$.
- `TameFrame.exists_unramified_of_addValuation_eq_zero`: if $\nu(y)=0$ for
  $y$ in `B.tameField`, the leading term has $n=0$ and $j=0$, so there is
  $c\in U$ with $\nu(c)=0$ and $\nu(y-c)>0$.

## Teichmüller representatives

`TameFrame.exists_teichmuller`: for $z\ne0$ in $\overline k$ there are
$t$ in `fixedFieldIntegers F` and $d>0$ with
`B.residue (residue t) = z` and $t^{q^d-1}=1$, where $q=|k|$. Since $z$ is
algebraic over $k$, $z^{q^d-1}=1$ for some $d>0$
(`exists_pow_card_pow_sub_one_eq_one`). The Library theorems `exists_teich`,
`mem_inertiaFixedField_of_pow_eq_one` and `isPrimitiveRoot_residue` give a
primitive $(q^d-1)$-th root of unity $\zeta$ in the integers of $\Omega$,
lying in $U$, whose residue is again primitive (the residue cardinality of
$F$ is $q$ by `A.card`). The preimage of $z$ under `B.residue` is a
$(q^d-1)$-th root of unity in the residue field of $U$, hence a power of the
residue of $\zeta$, and $t$ is that power of $\zeta$.
