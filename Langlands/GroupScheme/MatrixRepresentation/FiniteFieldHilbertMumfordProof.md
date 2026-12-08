# Rational Hilbert–Mumford for linear instability over a finite field

`Langlands.GroupScheme.MatrixRepresentation.finiteFieldRationalHilbertMumford`
proves `Langlands.GroupScheme.MatrixRepresentation.FiniteFieldRationalHilbertMumfordStatement.{u}`,
imported unchanged from
`Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumfordStatement`.
Let \(k\) be a finite field with algebraic closure \(\bar k\), \(H\) a
connected reductive group over \(k\) with affine structure morphism,
\(\rho\colon H\to\mathrm{GL}_n\) a matrix representation and \(v\in k^n\).
If the closed point \(0\) of \(\mathbb A^n_{\bar k}\) lies in the closure of
the orbit of \(v\) under \(H_{\bar k}\), then there is a cocharacter
\(\chi\colon\mathbb G_m\to H\) over \(k\) such that every coordinate of
\(\rho(\chi(t))v\in k[t,t^{-1}]^n\) has only strictly positive exponents
(`HasRationalLaurentContraction`).

This is Kempf's rational form of the Hilbert–Mumford criterion (Kempf,
*Instability in invariant theory*, Annals of Mathematics 108 (1978),
299–316), for a finite ground field.

## Implemented proof

The module also proves two auxiliary results.

- `exists_rationalPoint_rationalMatrix_eq_map`: for fields \(k\subset L\subset K\),
  an \(L\)-algebra \(A\), a morphism \(y\colon\operatorname{Spec}A\to H_L\) over
  \(\operatorname{Spec}L\) and an \(L\)-algebra map \(\iota\colon A\to K\),
  there is a \(K\)-point \(p\) of \(H_K\) whose matrix under \(\rho_K\) is
  \(\iota\) applied entrywise to `specMatrix` of \(y\) under \(\rho_L\). The point is
  \(\operatorname{Spec}\iota\) followed by \(y\) and the projection to \(H\),
  lifted to the fibre product \(H_K\); its matrix is computed with
  `specMatrix_baseChange` and `specMatrix_comp`.
- `exists_cocharacterOrbitOrderAtLeast_of_mem_closure_orbit`: under the
  hypotheses of the theorem, some cocharacter \(\chi\) of \(H_{\bar k}\)
  has `CocharacterOrbitOrderAtLeast` \(1\) at \(v\): every Laurent exponent of
  \(\rho(\chi(t))v\) is at least \(1\).

The theorem follows from the second result and
`hasRationalLaurentContraction_of_geometricContraction` (module
`Langlands.GroupScheme.MatrixRepresentation.FiniteFieldHilbertMumford.RationalContraction`),
which descends a geometric contracting cocharacter to the ground field when
\(k\) is perfect; finite fields are perfect.

The second result is proved as follows.

1. A maximal torus \(T\subset H\) over \(k\) exists (`maximalTorusExistence`)
   and splits over a finite Galois extension \(L/k\)
   (`torusFiniteGaloisSplitting`); \(L\) is finite and embeds into
   \(\bar k\) over \(k\). Then \(T_L\) is a split maximal torus of the
   connected reductive group \(H_L\) (`maximalTorusBaseChange`,
   `IsConnectedReductive.baseChange_of_algebraicExtension`), and \(L^n\) has a
   basis \(b\) of character vectors of \(\rho_L|_{T_L}\) with characters
   \(\theta_c\) (`exists_characterBasis`,
   `iSup_characterSpace_eq_top_of_isSplitTorus`).
2. If \(v=0\), the extension to \(\bar k\) of any cocharacter of \(T_L\) works,
   by `cocharacterOrbitVector_order_iff_tower`: the coordinates of \(v\) in
   the basis \(b\) all vanish.
3. Let \(v\neq0\) and \(w\) its image in \(L^n\). The closure hypothesis
   descends from \(\bar k\) to \(L\) (`zero_mem_closure_orbit_of_baseChange`).
   `exists_localField_point_of_mem_closure_orbit` gives a nonarchimedean local
   field \(F\), an \(L\)-algebra structure on \(\mathcal O_F\) and a point
   \(x\in H_L(F)\) with \(\rho(x)w\equiv0\) modulo \(\mathfrak m_F\).
4. `exists_weight_bound_of_localField` (Cartan decomposition) gives a
   cocharacter \(\nu\) of \(T_L\) and a point \(y\) of \(H_L\) over the residue
   field \(\kappa_F\) such that every nonzero coordinate \(c\) of
   \(\rho(y)w\) in the basis \(b\) has weight
   \(\langle\theta_c,\nu\rangle\ge1\).
5. The residue field \(\kappa_F\) is finite, hence algebraic over \(L\), so it
   has an \(L\)-embedding \(\iota\colon\kappa_F\to\bar k\)
   (`IsAlgClosed.lift`). The first auxiliary result turns \(y\) into a
   \(\bar k\)-point \(p\) of \(H_{\bar k}\) with
   \(\rho(p)=\iota(\rho(y))\). The coordinates of \(\rho(p)v\) in the basis
   \(b\) are \(\iota\) applied to those of \(\rho(y)w\), so each nonzero one
   has weight at least \(1\) against \(\nu\).
   `cocharacterOrbitVector_order_iff_tower` then shows that the extension
   \(\chi_0\) of \(\nu\) to \(\bar k\) has orbit order at least \(1\) at
   \(\rho(p)v\).
6. Conjugation by \(p\)
   (`cocharacterOrbitVector_order_iff_conjugation`, applied to
   \(\chi_0\circ\operatorname{inn}(p)^{-1}\)) moves this to the cocharacter
   \(\chi_0\circ\operatorname{inn}(p)^{-1}\) at \(v\).

The helper modules are in
`Langlands/GroupScheme/MatrixRepresentation/FiniteFieldHilbertMumford/`; each
has its own page.
