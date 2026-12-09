# Roots of the diagonal compact Cartan subalgebra of \(U(n-1,1)\)

For the diagonal compact Cartan subalgebra \(\mathfrak t\) = `clozelCartan n`
of \(\mathfrak u(n-1,1)\) (module `ClozelNoncompactUnitaryCartan`), this
module computes the objects of `HarishChandraParameter` and
`DiscreteSeriesParameter` in coordinates: the roots, the coroot vectors
and the pairing, regularity, the set `positiveRootsOfForm` of roots
pairing strictly positively with a form, and its half-sum. Forms on
\(\mathfrak t\) are written `cartanForm ν`, \(X\mapsto\sum_j\nu_jX_{jj}\)
(every real-linear form has this shape by `eq_cartanForm`).

## The forms \(e_p-e_q\)

- `rootForm p q` is the form \(X\mapsto X_{pp}-X_{qq}\), i.e.
  `cartanForm (Pi.single p 1 - Pi.single q 1)` (`rootForm_apply`).
- `rootForm_self`: \(e_p-e_p=0\); `rootForm_ne_zero`: \(e_p-e_q\ne0\)
  for \(p\ne q\); `rootForm_injOn`: \((p,q)\mapsto e_p-e_q\) is injective
  on the pairs with \(p\ne q\).

## Root spaces and roots

- `clozelCartan_lie_apply`: for \(X\in\mathfrak t\) and any matrix \(B\),
  \([X,B]_{pq}=(X_{pp}-X_{qq})B_{pq}\).
- `mem_rootSpace_clozelCartan`: read through the isomorphism
  `clozelComplexLieEquiv` \(\mathbb C\otimes\mathfrak g\cong
  M_n(\mathbb C)\), \(Y\) lies in the root space of \(\alpha\) if and only
  if \((X_{pp}-X_{qq})Y_{pq}=\alpha(X)Y_{pq}\) for all \(X\in\mathfrak t\)
  and all \(p,q\).
- `isRoot_clozelCartan_iff`: the roots of \(\mathfrak t\) (`IsRoot`: a
  nonzero form with nonzero root space) are exactly the \(e_p-e_q\) with
  \(p\ne q\). A nonzero \(Y\) in the root space of a nonzero \(\alpha\)
  has a nonzero entry \(Y_{pq}\), which forces \(\alpha=e_p-e_q\); and
  \(p\ne q\) since \(\alpha\ne0\). Conversely the preimage of the matrix
  unit \(E_{pq}\) is a nonzero element of the root space of \(e_p-e_q\).

## The trace form, coroots and the pairing

- `traceForm_clozel`: the trace form of the real algebra
  \(\mathrm{Unit}\to M_n(\mathbb C)\) is
  \(B(X,Y)=2n\operatorname{Re}\operatorname{tr}(XY)\); on \(\mathfrak t\),
  `traceForm_clozelDiag` gives
  \(B(\operatorname{diag}(is),\operatorname{diag}(it))=-2n\sum_js_jt_j\).
- `isCorootVector_cartanForm`: \(\operatorname{diag}(i\operatorname{Re}\nu
  /2n)\) is a coroot vector of `cartanForm ν`, i.e.
  \(-B(H,X)=\operatorname{Im}\lambda(X)\) for all \(X\in\mathfrak t\).
  `isCorootVector_clozelCartan_unique` shows coroot vectors are unique (the
  trace form is definite on \(\mathfrak t\)), so `corootVector_cartanForm`
  identifies `corootVector (cartanForm ν)` with this element.
- `rootPairing_cartanForm`: the pairing
  \(\langle\lambda,\alpha\rangle=\operatorname{Im}\lambda(H_\alpha)\) is
  \(\langle\)`cartanForm μ`, `cartanForm ν`\(\rangle=
  \sum_j\operatorname{Re}\mu_j\operatorname{Re}\nu_j/2n\).
  `rootPairing_rootForm`: with the root \(e_p-e_q\) it is
  \((\operatorname{Re}\mu_p-\operatorname{Re}\mu_q)/2n\).

## Regular forms, positively pairing roots and their half-sum

- `isRegularParameter_cartanForm_iff`: `cartanForm μ` is regular if and
  only if the real parts \(\operatorname{Re}\mu_j\) are pairwise distinct.
- `positiveRootsOfForm_cartanForm`: the roots pairing strictly positively
  with `cartanForm μ` (the set `positiveRootsOfForm`) are the
  \(e_p-e_q\) with \(\operatorname{Re}\mu_q<\operatorname{Re}\mu_p\).
  This formula holds for every \(\mu\). Only for regular \(\mu\) is
  this set a positive system (Knapp, *Representation Theory of Semisimple
  Groups*, 1986, §IX.7, p. 310, (9.49)). For singular \(\mu\) it is
  smaller: for \(n=2\) and \(\mu=0\) it is empty.
- `rhoCoeff μ j` is
  \(\tfrac12(\#\{k\mid\operatorname{Re}\mu_k<\operatorname{Re}\mu_j\}
  -\#\{k\mid\operatorname{Re}\mu_j<\operatorname{Re}\mu_k\})\), and
  `rho_positiveRootsOfForm_cartanForm` shows that the half-sum
  `RealReductiveGroup.rho` of the roots pairing positively with
  `cartanForm μ` is `cartanForm (rhoCoeff μ)`. For regular \(\mu\) this
  is the \(\rho\) of a positive system. The finsum over these roots is
  rewritten, by `rootForm_injOn`, as a sum over the
  pairs \((p,q)\) with \(\operatorname{Re}\mu_q<\operatorname{Re}\mu_p\);
  `cartanForm_sum` moves the sum inside `cartanForm`, and
  `sum_sum_ite_single` counts the pairs having \(j\) as first or second
  entry. `cartanFormHom` is `cartanForm` as an additive map.

For a regular \(\mu\) with \(\operatorname{Re}\mu_{j}\) in decreasing
order, `rhoCoeff μ` is \(\big(\tfrac{n-1}2,\tfrac{n-3}2,\dots,
\tfrac{1-n}2\big)\), the familiar \(\rho\) of \(\mathfrak{gl}_n\)
(Knapp, *Representation Theory of Semisimple Groups*, 1986, Chapter IX
and §XII.7, for the roots of a compact Cartan subalgebra of
\(\mathfrak u(p,q)\)).
