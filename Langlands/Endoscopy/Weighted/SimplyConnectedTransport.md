# Root data of a simply connected cover from that of the Levi component

The module `Langlands.Endoscopy.Weighted.SimplyConnectedWeight` proves
`IsCoverComparison.twistedWeight_eq`. That theorem is the Euclidean form of
Waldspurger's equality
\(v^L_R(l) = v^{L_{sc}}_{R_{sc}}(l)\) for \(l\in L_{sc}(F)\), from
*À propos du lemme fondamental pondéré tordu* (Math. Ann. 343, 2009), §4.3,
p. 147. It has hypotheses on both sides of a cover comparison
`IsCoverComparison ι Rs as R a`. This module shows that the hypotheses on the
side of the cover, `Rs` and `as`, follow from those on the side of `R` and
`a`. Then `twistedWeight_eq'` needs hypotheses on the side of `R` only.

Mathematically, the roots, Levi subgroups and chambers of \(L_{sc}\) are
those of \(L\), and the isogeny identifies \(\mathfrak a_{R_{sc}}\) with
\(\mathfrak a_R^L\). So every structure on the side of \(L_{sc}\) is carried
from the side of \(L\). The results below check this for the Euclidean
definitions of `GMFamily`.

## Results

Throughout, `hc : IsCoverComparison ι Rs as R a`.

- `isRootSet`: if `R` is a root set (`IsRootSet`), so is `Rs`. The isometry
  preserves inner products and is injective, so it carries the reflection
  of \(\beta\) in \(\alpha\) to the reflection of \(\iota\beta\) in
  \(\iota\alpha\), and the Cartan integers agree.
- `inner_root_starProjection`: a root of `R` pairs with a point \(y\) as it
  pairs with the projection of \(y\) to the orthogonal complement of
  `centralSpace R`.
- `isLeviSpace`: if `a` is a Levi space for `R`, that is, `a = leviSpaceOf R h₀`,
  then `as = leviSpaceOf Rs x₀`. Here \(\iota x_0\) is the projection of
  \(h_0\) to the orthogonal complement of `centralSpace R`.
- `leviMap`: the linear map `as →ₗ[ℝ] a` given by \(\iota\). It is
  injective (`leviMap_injective`).
- `restrictedRoot_map`: if `a` is a Levi space, then for every
  \(\beta\in E'\),
  `restrictedRoot a (ι β) = hc.leviMap (restrictedRoot as β)`.
  That is, the projection of \(\iota\beta\) to `a` is \(\iota\) of the
  projection of \(\beta\) to `as`. The vector \(\iota\beta\) lies in the
  orthogonal complement of `centralSpace R`. In `a`, which contains the
  central space, the part of that complement is \(\iota(\)`as`\()\).
- `map_mem_posSet_iff`: for \(\beta, x\in E'\), \(\iota\beta\) lies in
  `posSet R (ι x)` exactly when \(\beta\) lies in `posSet Rs x`.
- `map_mem_restrictedRoots_iff`, `exists_eq_of_mem_restrictedRoots` and
  `map_mem_simpleRoots_iff`: when `a` is a Levi space, `leviMap`
  identifies the restricted roots and the simple roots of the chamber
  `posSet Rs x` with those of `posSet R (ι x)`. The restricted roots of
  `posSet R (ι x)` all lie in the range of `leviMap`. The statement for
  simple roots uses that `leviMap` is linear and injective, so it respects
  the condition of not being a sum of two restricted positive roots.
- `isAdjacentAlong_map`: when `a` is a Levi space, if `posSet Rs x` and
  `posSet Rs x'` are adjacent along \(v\) (`IsAdjacentAlong`), then
  `posSet R (ι x)` and `posSet R (ι x')` are adjacent along `hc.leviMap v`.
- `isPositiveOrthogonalSet`: let `a` be a Levi space. Let heights
  `Hs : Finset E' → as` and `H : Finset E → a` satisfy the compatibility
  `hheight` of `IsCoverComparison.projectedWeight_eq`:
  \[
    \iota\bigl(H_s(\operatorname{posSet} R_s\, x)\bigr)
      = \operatorname{pr}_{(\mathfrak a_R)^\perp}
        H(\operatorname{posSet} R\,(\iota x))
    \quad\text{for every regular point } x \text{ of } a_s.
  \]
  If \(-H\) is a positive orthogonal set for `R` and `a`, then so is
  \(-H_s\) for `Rs` and `as`. For adjacent chambers along \(v\) the
  difference of the values of \(-H\) at the image chambers is \(r\,\iota v\)
  with \(r\ge 0\). Projecting to the orthogonal complement of the central
  space and applying `hheight` gives
  \(\iota(-H_{s,S}+H_{s,S'}) = r\,\iota v\). Injectivity of \(\iota\) then
  gives the condition for `Rs`.
- `twistedWeight_eq'`: assume `WeightHullStatement` (hypothesis `hW`). Let
  `R` be a root set with Levi space `a`, let \(-H\) be a positive orthogonal
  set, and assume `hheight`. Then
  `twistedWeight R a H = twistedWeight Rs as Hs`. It applies
  `IsCoverComparison.twistedWeight_eq` with the hypotheses on the side of
  `Rs` given by `isRootSet`, `isLeviSpace` and `isPositiveOrthogonalSet`.

## Scope

- `twistedWeight_eq'` depends on `WeightHullStatement`, which it takes as a
  hypothesis; this file does not prove it.
- Positivity of \(-H\), and the compatibility `hheight` of the heights, are
  hypotheses. The file does not construct Iwasawa heights.
