# The compact Cartan subgroup of \(U(n-1,1)\) and analytic integrality

For the diagonal compact Cartan subalgebra \(\mathfrak t\) = `clozelCartan n`
of \(\mathfrak u(n-1,1)\) (modules `ClozelNoncompactUnitaryCartan` and
`ClozelNoncompactUnitaryRoots`), this module describes the compact Cartan
subgroup \(B\) = `compactCartanSubgroup (clozelCartan n)` of the group
\({}^0G=U(n-1,1)\) of `clozelNoncompactZero n`. It finds the continuous
characters of \(B\) and their differentials. From these it determines the
analytically integral forms `cartanForm ν` and the regular Harish-Chandra
parameters on \(\mathfrak t\).

## Matrices of group elements

- `clozelMatrix g` is the matrix in \(M_n(\mathbb C)\) of
  \(g\in{}^0G\). It is multiplicative (`clozelMatrix_mul`,
  `clozelMatrix_one`, `clozelMatrix_mul_inv`, `clozelMatrix_inv_mul`) and
  injective (`clozelMatrix_injective`), and its entries depend
  continuously on \(g\) (`continuous_clozelMatrix_apply`).
  `clozelMatrix_eq_toUnits` identifies it with the image of \(g\) under
  `toUnits`.
- `clozelMatrix_adjoint`: \(\operatorname{Ad}(g)X=gXg^{-1}\) on matrices.
- `clozelMatrix_exp`: the exponential of \(\operatorname{diag}(it)\) is
  \(\operatorname{diag}(e^{it_1},\dots,e^{it_n})\) (`circlePoint`).

## \(B\) is diagonal

- `clozelMatrix_isDiag`: every \(b\in B\) has a diagonal matrix. Indeed
  \(b\) commutes with \(H=\operatorname{diag}(i\cdot0,i\cdot1,\dots,
  i(n-1))\in\mathfrak t\), and the \((p,q)\) entry of \(bH=Hb\) reads
  \(b_{pq}(q-p)i=0\).
- `clozelMatrix_mul_apply_self`: diagonal entries of products in \(B\)
  multiply. `clozelMatrix_apply_self_ne_zero`: they are nonzero.

## Characters of \(B\)

- `clozelTorusCoord j` is the continuous character \(b\mapsto b_{jj}\) of
  \(B\) (`coe_clozelTorusCoord`, `continuous_clozelTorusCoord`).
- `clozelTorusCharacter m` is the continuous character
  \(b\mapsto\prod_j b_{jj}^{m_j}\) for \(m\in\mathbb Z^n\)
  (`continuous_clozelTorusCharacter`).
- `isCharacterDifferential_clozelTorusCharacter`: its differential is
  `cartanForm m`. If \(b=\exp(\operatorname{diag}(it))\), then
  \(\prod_j b_{jj}^{m_j}=\prod_j e^{im_jt_j}=e^{i\sum_j m_jt_j}\), and
  `cartanForm m` takes the value \(i\sum_j m_jt_j\) on
  \(\operatorname{diag}(it)\).

## Analytically integral forms

`isAnalyticallyIntegral_cartanForm_iff`: `cartanForm ν` is analytically
integral (the differential of a continuous character of \(B\)) if and
only if every \(\nu_j\) is an integer. If \(\xi\) has differential
`cartanForm ν`, then \(\exp(\operatorname{diag}(2\pi i\,e_j))=1\) gives
\(1=\xi(1)=e^{2\pi i\nu_j}\), so \(\nu_j\in\mathbb Z\). Conversely, for
integral \(\nu\) the character `clozelTorusCharacter ν` has differential
`cartanForm ν`.

## Harish-Chandra parameters

- `rootForm_clozelCartanElem`: \((e_p-e_q)(\operatorname{diag}(is))=
  i(s_p-s_q)\). `im_I_mul_sub` takes the imaginary part.
- `eq_positiveRootsOfForm_of_isDominant`: for regular `cartanForm μ`, every
  positive system \(\Delta\) making `cartanForm μ` dominant equals
  `positiveRootsOfForm (cartanForm μ)`, the set of roots pairing positively
  with `cartanForm μ`. Every root of \(\Delta\) pairs nonnegatively and, by
  regularity, nonzero. Conversely, if \(e_p-e_q\) pairs positively but lies
  outside the positive system of \(\operatorname{diag}(is)\), then
  \(e_q-e_p\) lies in it and pairs negatively, contradicting dominance.
- `isHarishChandraParameter_cartanForm_iff`: a regular `cartanForm μ` is a
  Harish-Chandra parameter (`IsHarishChandraParameter`: \(\lambda-\rho_\Delta\)
  is analytically integral for a positive system \(\Delta\) making
  \(\lambda\) dominant) if and only if every \(\mu_j-\)`rhoCoeff μ j` is an
  integer. For the forward direction, the previous item identifies
  \(\Delta\), `rho_positiveRootsOfForm_cartanForm` computes \(\rho_\Delta\) as
  `cartanForm (rhoCoeff μ)`, and integrality is read off coordinatewise. For
  the converse, \(\Delta\) is the set of roots pairing positively with
  `cartanForm μ`. It is the positive system of the regular element
  \(\operatorname{diag}(i\operatorname{Re}\mu)\) (Knapp, *Representation
  Theory of Semisimple Groups*, 1986, §IX.7, p. 310, (9.49)).
