# Matrices of a representation along morphisms into the group scheme

Let \(\rho\colon G\to\mathrm{GL}_n\) be a matrix representation of a group
scheme \(G\) over \(\operatorname{Spec}R\). This file attaches a matrix to every
scheme morphism into the underlying scheme of \(G\), not only to points over
\(\operatorname{Spec}R\), and records how it behaves under composition and
base change. It is bookkeeping: the matrix of a point is the matrix of its
underlying morphism, and the statements below are what the definitions give.

## Definitions

- `leftMatrix ρ y`, for a morphism \(y\colon Y\to G\) of schemes, is the
  \(n\times n\) matrix over \(\Gamma(Y,\mathcal O_Y)\) whose \((r,s)\) entry is
  the pull-back along \(\rho\circ y\) of the coordinate function
  \(x_{rs}\) of \(\mathrm{GL}_n\) (`GeneralLinear.entrySection`).
- `specMatrix ρ y`, for \(y\colon\operatorname{Spec}A\to G\), is
  `leftMatrix ρ y` with its entries carried to \(A\) by
  \(\Gamma(\operatorname{Spec}A)\cong A\) (`Scheme.ΓSpecIso`).

## Results

- `pointMatrix_eq_leftMatrix`: the Library's `pointMatrix` of a point
  \(x\colon T\to G\) over \(\operatorname{Spec}R\) is `leftMatrix` of the
  underlying morphism.
- `leftMatrix_comp`: \(\mathrm{leftMatrix}(f\circ y)\) is
  \(\mathrm{leftMatrix}(y)\) with \(f^*\) applied entrywise.
- `leftMatrix_baseChange`, `specMatrix_baseChange`: for the base change
  \(\rho_{R'}\) of \(\rho\) along \(\operatorname{Spec}R'\to\operatorname{Spec}R\),
  the matrix of \(y\colon Y\to G_{R'}\) equals the matrix under \(\rho\) of
  \(y\) followed by the projection \(G_{R'}\to G\).
- `specMatrix_comp`: for a ring map \(f\colon A\to B\),
  \(\mathrm{specMatrix}(\operatorname{Spec}f\circ y)=f(\mathrm{specMatrix}(y))\)
  entrywise.
- `rationalMatrix_eq_specMatrix`: the Library's `rationalMatrix` of an
  \(R\)-point equals `specMatrix` of its underlying morphism.
- `rationalMatrix_baseChangeSectionHom`: for a ring map \(f\colon R\to A\) and
  an \(R\)-point \(y\) of \(G\), the matrix of its restriction
  `baseChangeSectionHom (Spec.map f) G y`, an \(A\)-point of \(G_A\), is
  \(f\) applied entrywise to the matrix of \(y\).
- `ΓSpecIso_scalarMap`: over \(\operatorname{Spec}A\), viewed over
  \(\operatorname{Spec}R\) by a ring map \(f\), the Library's `scalarMap`
  becomes \(f\) under \(\Gamma(\operatorname{Spec}A)\cong A\).
- `specMatrix_mulVec_of_mem_characterSpace`: let \(G\) be over a field \(L\),
  \(i\colon T\to G\) a homomorphism from a commutative group scheme with affine
  structure morphism, and \(w\in L^n\) a vector of the character space of
  \(\rho\circ i\) for the character \(\theta\). For a ring map
  \(f\colon L\to A\) and a morphism \(\sigma\colon\operatorname{Spec}A\to T\)
  over \(\operatorname{Spec}L\),
  \[
  \mathrm{specMatrix}(i\circ\sigma)\,f(w)=\theta(\sigma)\,f(w),
  \]
  where \(\theta(\sigma)\in A^\times\) is `characterEval θ` read in \(A\).

## Proofs

`leftMatrix_comp` and `specMatrix_comp` unfold the definitions and use
naturality of \(\Gamma(\operatorname{Spec}-)\cong\mathrm{id}\)
(`Scheme.ΓSpecIso_naturality`). `leftMatrix_baseChange` reads both sides as
`pointMatrix` of points (over \(\operatorname{Spec}R'\) and over
\(\operatorname{Spec}R\)) and uses the Library's `pointMatrix_baseChange`.
`rationalMatrix_eq_specMatrix` compares entries through
`rationalMatrix_apply_apply`. `rationalMatrix_baseChangeSectionHom` combines
these with the Library's `baseChangeSectionHom_fst`, which identifies the
projection of a restricted section with \(\operatorname{Spec}f\) followed by the
section. The eigen-equation is the Library's `characterSpace_pointMatrix`
applied to the point \(\sigma\), together with `pointMatrix_restrict` and
`ΓSpecIso_scalarMap`.
