# Linearity of the continued long intertwining integral and of its normalized limit

Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984,
§II.1, pp. 113–114) normalize the long intertwining operator at an
exceptional quasicharacter \(\omega\) as
\[
\tilde I_{w_0}(f,\omega)=\lim_{\omega'\to\omega}
\Bigl(\prod_{\alpha>0}L\bigl((\omega')_\alpha^{\,n}\bigr)\Bigr)^{-1}
I_{w_0}(f,\omega').
\]
The operator is linear in \(f\), a fact the paper uses without comment. The
module `KPExceptionalLongResidueLinearity` proves this linearity for the data
of `KPExceptionalLongResidueLocalFactorizationProperties`.

## Setting

Let \(K\) be a number field and \(D\) the restricted product cocycle data of
rank \(r\) and degree \(n\ne 0\) for the Kazhdan–Patterson cover, with finite
coefficient group \(A\) killed by \(n\), local extensions that are
topological groups with locally homeomorphic projections, eventually open
lifted levels, and a lift \(\sigma\) of the rational embedding. Fix the cover
parameter \(c\), a character \(\omega\) of the preimage of the power center
that is a Kazhdan–Patterson Eisenstein character, a Kazhdan–Patterson
Eisenstein exponent \(l\), and a covolume-one Haar measure \(\mu\) on the
adeles. Write \(S=\mathcal F_0(\omega)\) for `kpEisensteinSections`.

Call \(\nu\) *in the convergence chamber* when \(l+\operatorname{Re}\nu-\rho\)
lies in the open dominant Weyl chamber, \(\rho\) the half-sum of the positive
roots; equivalently every adjacent difference
\((l+\operatorname{Re}\nu)_i-(l+\operatorname{Re}\nu)_{i+1}\) is strictly
greater than \(1\) (`IsKPEisensteinDominant`). This is the range of absolute
convergence of Kazhdan–Patterson §II.1, pp. 108–109. The family \(Iw\) is
assumed to satisfy: whenever \(\nu\) is in the convergence chamber,
\(f\in S\), and \(t\) is an Iwasawa diagonal
of \(p(g)\), the long intertwining integral of the flat family through \(f\)
at \(\nu\), evaluated at \(g\), equals the height character of the reversed
parameter at \(t\) times \(Iw\,\nu\,f\,g\).

## Results

- `flatBorelFamily_add_smul`: the flat family through \(af+bf'\) at \(\nu\) is
  \(a\) times the flat family through \(f\) plus \(b\) times the one through
  \(f'\). The flat family multiplies a function pointwise by a height factor
  that does not depend on the function.
- `borelIntertwiningIntegral_add_smul`: if the intertwining integrands of
  \(F\) and \(F'\) at \(g\) are integrable for the product measure, then the
  intertwining integral of \(aF+bF'\) at \(g\) is \(a\) times that of \(F\)
  plus \(b\) times that of \(F'\). The integrand of \(aF+bF'\) is the same
  linear combination of the integrands, so this is linearity of the Bochner
  integral.
- `kpLongIntertwining_add_smul_of_dominant`: for \(\nu\) in the convergence chamber,
  \(Iw\,\nu\) is linear on \(S\). The proof chooses an Iwasawa diagonal \(t\)
  of \(p(g)\) (`exists_isBorelIwasawaDiagonal`). The integrands are integrable
  by the absolute convergence part of
  `kpBorelConstantTerm_kpEisensteinSeries_flatBorelFamily`, so the two lemmas
  above express the intertwining integral of the combination. The assumed
  formula turns it into the height character times \(Iw\). The height
  character is an exponential (`borelHeightCharacter_eq_exp_sum`), hence
  nonzero, and it cancels.
- `kpLongIntertwining_add_smul`: if moreover \(\nu\mapsto Iw\,\nu\,f\,g\) is
  meromorphic with domain of holomorphy \(V\) for all \(f\in S\) and all
  \(g\), then \(Iw\,\nu\) is linear on \(S\) for every \(\nu\in V\). Both
  sides of the identity are meromorphic with domain \(V\): the right side by
  `mul_const` and `add_sameDomain`. They agree on the convergence chamber, which
  is open and nonempty (`isOpen_setOf_isKPEisensteinDominant`,
  `nonempty_setOf_isKPEisensteinDominant`). The identity theorem
  `IsMeromorphicOn.eq_of_eqOn_isOpen` gives equality on \(V\).
- `IsKPExceptionalResidue.add_smul_of_linear`: for any set \(S'\) of
  functions, let \(\tilde I\) be a limit of \(Iw\) at \(0\) normalized as the
  residues (`IsKPExceptionalResidue`), with every \(\Lambda_{ij}\)
  (\(i<j\)) meromorphic on \(\mathbb C\) and \(V\) dense. If \(f\), \(f'\)
  and all their linear combinations lie in \(S'\), and \(Iw\,\nu\) is linear
  on them for every \(\nu\in V\), then
  \(\tilde I(af+bf')=a\,\tilde I f+b\,\tilde I f'\). The filter of the limit
  is nontrivial (`neBot_nhdsWithin_kpExceptionalResidueDomain`). On its
  domain the normalized values of the combination equal the combination of
  the normalized values, whose limit is \(a\,\tilde I f\,g+b\,\tilde I f'\,g\).
  Limits along a nontrivial filter are unique (`tendsto_nhds_unique`).
- `kpLongResidue_add_smul`: under the assumptions of
  `kpLongIntertwining_add_smul`, with every \(\Lambda_{ij}\) (\(i<j\))
  meromorphic on \(\mathbb C\), a limit \(\tilde I\) of \(Iw\) normalized as
  the residues on \(S\) is linear on \(S\). The density of \(V\) is part of
  the meromorphy of \(\nu\mapsto Iw\,\nu\,0\,1\), and \(S\) is a submodule.
  The previous two results then apply.
