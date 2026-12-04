# Finite Laurent functions on the unramified parameter torus

The unramified twists of a principal-series datum of a cover of
\(\mathrm{GL}_r\) are parametrized by \(z\in(\mathbb C^\times)^r\). A
finite Laurent polynomial is an element \(p\) of the group algebra
`AddMonoidAlgebra ℂ (Fin r → ℤ)`, and its value at \(z\) is
`Plancherel.finiteLaurentEvaluation z p`, that is
\(\sum_e p_e\prod_i z_i^{e_i}\) (module
`Langlands.Representation.Plancherel.RationalUnramifiedDensity`).

## Definition

- `IsFiniteLaurentOn S f`: there is one finite Laurent polynomial \(p\)
  with \(f(z)=p(z)\) for every \(z\in S\). Polynomial dependence of this
  kind on the unramified parameter is what the continuation of the
  standard intertwining operators in Kazhdan and Patterson, *Metaplectic
  forms*, Publ. Math. IHÉS 59 (1984), pp. 66–67, rests on.

## Uniqueness

- `finiteLaurent_eq_of_eqOn_open`: two finite Laurent polynomials with the
  same values on a nonempty open subset of \((\mathbb C^\times)^r\) are
  equal. The proof applies the Library's
  `Plancherel.finiteLaurent_eq_zero_of_eval_on_open` to their difference.
- `IsFiniteLaurentOn.eq_of_eqOn_open`: hence two polynomials representing
  the same function on a nonempty open set are equal, so a finite Laurent
  function on such a set has a unique polynomial.

## Permuting the coordinates

- `finiteLaurentEvaluation_comp_perm`: for a permutation \(\pi\),
  evaluating \(p\) at \(z\circ\pi\) is evaluating at \(z\) the polynomial
  obtained by mapping each exponent \(e\) to \(e\circ\pi^{-1}\). The proof
  is by induction on \(p\); on a monomial it reindexes the product by
  \(\pi\).
- `IsFiniteLaurentOn.comp_perm`: if \(f\) is a finite Laurent function on
  \(S\), then \(z\mapsto f(z\circ\pi)\) is one on the preimage of \(S\)
  under \(z\mapsto z\circ\pi\).

## Closure properties

`IsFiniteLaurentOn.mono` (restriction to a subset), `congr` (change of the
function on \(S\)), `const`, `eval` (the value of a given polynomial),
`monomial` (\(z\mapsto\prod_i z_i^{e_i}\)), `add`, `sub`, `mul`,
`const_mul`, and finite `sum` and `prod` over a `Finset`. Each is proved
by taking the corresponding operation on the polynomials, using that
evaluation is a ring homomorphism.
