# Weights of a Levi component and of its simply connected cover

Waldspurger, *À propos du lemme fondamental pondéré tordu* (Math. Ann. 343,
2009), §4.3, at the end of the proof of the lemma on p. 147, uses the equality
\[
  v^{Q_L}_R(l) = v^L_R(l) = v^{L_{sc}}_{R_{sc}}(l), \qquad l \in L_{sc}(F).
\]
Here \(L\) is a Levi component, \(L_{sc}\) is the simply connected cover of
its derived group, and \(R_{sc}\) is the Levi subgroup of \(L_{sc}\) lying
over \(R\). The second equality says that the weight of \(l\) does not change
when \(L\) is replaced by \(L_{sc}\). This module proves that equality in the
Euclidean setting of `GMFamily`, for heights given abstractly. This file
does not treat the first equality, which compares the weight for the face
\(Q_L\) with the weight of \(L\).

## The comparison data

`IsCoverComparison ι Rs as R a` is a Prop-valued structure. It takes a
linear isometry \(\iota : E' \to E\) of finite-dimensional real inner product
spaces, a root set `Rs` with Levi space `as` in \(E'\), and a root set `R`
with Levi space `a` in \(E\). Its three fields say:

- `range`: the range of \(\iota\) is \((\mathfrak a_R)^\perp\), the orthogonal
  complement of `centralSpace R`, the common kernel of the roots in `R`;
- `roots`: \(\iota\) maps `Rs` onto `R`, as sets;
- `levi`: `as` is the preimage of `a` under \(\iota\).

This models the situation on p. 147. Take \(E'=\mathfrak a_{T_{sc}}\) for a
maximal torus \(T_{sc}\subset L_{sc}\) with image \(T\subset L\), and take
\(E=\mathfrak a_T\). The isogeny \(T_{sc}\to T\) induces an injection
\(E'\to E\) whose image is the span of the coroots of \(L\), which is the
orthogonal complement of \(\mathfrak a_L\). The roots of \(L_{sc}\) are those
of \(L\). With compatible invariant quadratic forms the injection is an
isometry. Then \(\mathfrak a_{R_{sc}}\) is identified with
\(\mathfrak a_R\cap\mathfrak a_L^\perp=\mathfrak a_R^L\). The Lean structure
records only these Euclidean consequences. It does not mention groups,
tori or isogenies.

## Results

- `projectedWeight_eq_of_linearIsometryEquiv`: let
  \(e : V' \to V\) be a linear isometry equivalence between subspaces of
  \(E'\) and \(E\). Suppose \(e\) maps the set of projections to \(V'\) of a
  finite family \(Y'\) onto the set of projections to \(V\) of a finite
  family \(Y\). Then `projectedWeight V Y = projectedWeight V' Y'`. The
  proof uses that \(e\) maps convex hulls to convex hulls and preserves
  Lebesgue measure.
- Basic consequences of `IsCoverComparison`:
  - `centralSpace_eq_bot`: the central space of `Rs` is zero.
  - `mem_relativeSpace_iff`: `relativeSpace Rs as` equals `as`.
  - `restrictedRoot_eq_zero_iff`: when `a` is a Levi space, a root of `Rs`
    restricts to zero on `as` exactly when its image restricts to zero on `a`.
  - `isRegular_map`: \(\iota\) maps regular points of `as` to regular points
    of `a`.
  - `exists_isRegular_posSet_eq`: every chamber of `a`, given as `posSet R h`
    at a regular point \(h\), is `posSet R (ι x)` for a regular point \(x\) of
    `as`.
  The relevant point \(x\) is the preimage of the projection of \(h\) to
  \((\mathfrak a_R)^\perp\). That projection pairs with every root as \(h\)
  does, and it stays in `a` because a Levi space contains the central space
  (`starProjection_mem`).
- `relativeIsometry`: the linear isometry equivalence from
  `relativeSpace Rs as` onto `relativeSpace R a` induced by \(\iota\).
- `projectedWeight_eq`: let `a` be a Levi space. Let heights
  `Hs : Finset E' → as` and `H : Finset E → a` satisfy
  \[
    \iota\bigl(H_s(\operatorname{posSet} R_s\, x)\bigr)
      = \operatorname{pr}_{(\mathfrak a_R)^\perp}
        H(\operatorname{posSet} R\,(\iota x))
  \]
  for every regular point \(x\) of `as` (hypothesis `hheight`). Then the
  projected weights of the negative heights agree:
  \[
    \texttt{projectedWeight}\ (\texttt{relativeSpace } R\ a)\ (P\mapsto -H_P)
     = \texttt{projectedWeight}\ (\texttt{relativeSpace } R_s\ a_s)\
        (S\mapsto -H_{s,S}).
  \]
  On `a`, projection to `relativeSpace R a` equals projection to
  \((\mathfrak a_R)^\perp\) (`starProjection_relativeSpace`). So
  `relativeIsometry` carries the projected point of the chamber
  `posSet Rs x` to the projected point of `posSet R (ι x)`. By
  `exists_isRegular_posSet_eq` these chambers exhaust `parabolics R a`.
- `twistedWeight_eq`: assume `WeightHullStatement` (hypothesis `hW`). Assume
  also that `Rs` and `R` are root sets with Levi spaces `as` and `a`, that
  \(-H_s\) and \(-H\) are positive orthogonal sets, and `hheight`. Then
  `twistedWeight R a H = twistedWeight Rs as Hs`. The proof rewrites both
  sides as projected weights by `WeightHullStatement` and applies
  `projectedWeight_eq`.

In `hheight`, the heights \(H_s\) of the simply connected group are compared
with the projections of the heights \(H\) to \((\mathfrak a_R)^\perp\). For
\(l\in L_{sc}(F)\) this is the relation between \(H_{P_{sc}}(l)\) and
\(H_P(l)\). Only the part of \(H_P\) orthogonal to \(\mathfrak a_L\) enters
the weight.

## Scope

- `twistedWeight_eq` depends on `WeightHullStatement`, which it takes as a
  hypothesis; this file does not prove it.
- The root-set, Levi-space and positivity conditions on the `Rs` side are
  hypotheses of `twistedWeight_eq`. This file does not derive them from the
  `R` side.
- The heights are arbitrary functions satisfying `hheight`. The file does not
  construct the Iwasawa heights of \(L\) or \(L_{sc}\).
- `projectedWeight_eq` needs no positivity, no root-set condition and no
  Levi condition on `Rs` and `as`. It needs only that `a` is a Levi space for
  `R`.
