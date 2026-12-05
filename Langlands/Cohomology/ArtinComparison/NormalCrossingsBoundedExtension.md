# Bounded holomorphic functions on finite coverings of normal crossings complements

The module `Langlands.Cohomology.ArtinComparison.NormalCrossingsBoundedExtension`
splits `NormalCrossingsComplementRiemannExistenceStatement` (in
`Langlands.Cohomology.ArtinComparison.NormalCrossingsRiemannExistence`) into an
analytic extension step and an algebraization step, following step c) of the
proof of SGA 1, Exposé XII, Théorème 5.1. It contains:

- four definitions: `complexLocalValue`, `IsComplexAnalyticAt`,
  `IsBoundedCoveringFunctionOn` and `HasLocallyFreeBoundedFunctions`;
- two proposition-valued definitions:
  `NormalCrossingsLocallyFreeBoundedFunctionsStatement` (the extension step)
  and `LocallyFreeBoundedFunctionsAlgebraizationStatement` (the
  algebraization step);
- one theorem, `normalCrossingsComplementRiemannExistence_of_boundedFunctions`,
  which derives `NormalCrossingsComplementRiemannExistenceStatement` from the
  two statements.

This file states the two statements and proves neither.

Throughout, `X R : Over (Spec (.of ℂ))` are complex schemes, `j : X ⟶ R`, and
`complexPoints X` is \(X(\mathbf C)\) with its ordinary topology. For
`T : TopCat` and `π : T ⟶ complexPoints X` write
\(\rho = j \circ \pi : T \to R(\mathbf C)\); in Lean this is
`π ≫ (schemePointTopCatFunctor ℂ ℂ).map j`.

## Holomorphic functions on complex points

`complexLocalValue Y U a y` is the value at the complex point `y` of the
section `a` of the structure sheaf of `Y.left` over the Zariski open `U`, and
`0` when `y` is not in `U`. It is the Library's
`Langlands.AlgebraicGeometry.PointManifold.localValue`, evaluated at the
point `(rationalPointEquiv ℂ Y).symm y` (the same point, viewed as a morphism
from `Spec ℂ` with the identity structure map).

`IsComplexAnalyticAt f y`, for `f : complexPoints Y → ℂ`, says: there are a
Zariski open `U` containing `y`, sections \(a_1, \dots, a_m\) of the
structure sheaf over `U` and a function \(F : \mathbf C^m \to \mathbf C\),
analytic at \((a_1(y), \dots, a_m(y))\), such that
\(f(y') = F(a_1(y'), \dots, a_m(y'))\) for all \(y'\) near \(y\).

Sections enter this definition only through their scalar values at complex
points, so it is a condition on scalar functions on \(Y(\mathbf C)\).

For a reduced complex variety it is the local holomorphy of Serre's
analytic space associated with the variety (GAGA, n° 1 and n° 5). There a
holomorphic germ on an analytic subset of \(\mathbf C^N\) is the restriction
of a holomorphic germ on \(\mathbf C^N\), and the analytic structure of the
variety is transported by algebraic charts \(V \to \mathbf C^N\) of Zariski
opens, whose coordinates are regular functions on \(V\). The definition above
allows any finite family of local sections instead of chart coordinates. On
an affine open neighbourhood of finite type each such section is a polynomial
in the chart coordinates, so the two definitions agree. For a scheme locally
of finite type over \(\mathbf C\), the same argument shows that the predicate
describes the holomorphic functions on the reduced analytic space.

On an arbitrary complex scheme the predicate does not see nilpotents. For
\(Y = \operatorname{Spec} \mathbf C[\varepsilon]/(\varepsilon^2)\) the germs
it allows at the only complex point form \(\mathbf C\), because \(\varepsilon\)
takes the value \(0\), whereas the analytic structure sheaf of SGA 1, Exposé
XII, Théorème et définition 1.1, keeps \(\varepsilon\). The two statements
below use the predicate only near points where the scheme is smooth, where it
is ordinary holomorphy in étale coordinates.

## Bounded holomorphic functions on a covering

`IsBoundedCoveringFunctionOn j π V f`, for `V : Set (complexPoints R)` and
`f : T → ℂ`, says two things:

1. at every `t : T` with \(\rho(t) \in V\) there is `g : complexPoints X → ℂ`
   with `IsComplexAnalyticAt g (π t)` and \(f = g \circ \pi\) near \(t\);
2. every \(r \in V\) has a neighbourhood \(N\) and a constant \(C\) with
   \(|f(t)| \le C\) whenever \(\rho(t) \in N \cap V\).

So \(f\) is holomorphic on \(\rho^{-1}(V)\) for the complex structure that
makes \(\pi\) locally biholomorphic, and locally bounded near the points of
\(V\), including the points of \(V\) outside \(j(X(\mathbf C))\). The
restrictions of these functions to \(\rho^{-1}(V)\), for \(V\) open, are
the sections over \(V\) of a sheaf of algebras \(\mathcal A\) on
\(R(\mathbf C)\). Over \(j(X(\mathbf C))\) and
for \(\pi\) with finite fibres, the boundedness condition is automatic and
\(\mathcal A\) is the direct image of the holomorphic functions on \(T\).

`HasLocallyFreeBoundedFunctions j π` says that \(\mathcal A\) is a locally
free module of finite rank over the sheaf of holomorphic functions on
\(R(\mathbf C)\). Precisely, every point \(r\) of \(R(\mathbf C)\) has an open
neighbourhood \(V\), with a natural number \(d\) and functions
\(e_1, \dots, e_d : T \to \mathbf C\) satisfying
`IsBoundedCoveringFunctionOn j π V`, such that for every open
\(V' \subseteq V\):

- (spanning) every `f` with `IsBoundedCoveringFunctionOn j π V' f` can be
  written \(f(t) = \sum_i a_i(\rho(t))\, e_i(t)\) for all \(t\) with
  \(\rho(t) \in V'\), with each `a i : complexPoints R → ℂ` complex analytic
  at every point of \(V'\);
- (independence) if functions \(a_i\), complex analytic at every point of
  \(V'\), satisfy \(\sum_i a_i(\rho(t))\, e_i(t) = 0\) for all \(t\) with
  \(\rho(t) \in V'\), then every \(a_i\) vanishes on \(V'\).

That is, \(e_1, \dots, e_d\) is a basis of \(\mathcal A|_V\) over the
holomorphic functions on \(V\).

## The statement `NormalCrossingsLocallyFreeBoundedFunctionsStatement`

For all complex schemes \(X, R\) and `j : X ⟶ R` with
`IsStrictNormalCrossingsComplement j` (see
`Langlands.AlgebraicGeometry.NormalCrossingsComplement`), and every covering
map `π : T ⟶ complexPoints X` with finite fibres,
`HasLocallyFreeBoundedFunctions j π` holds. No smoothness, properness or
surjectivity is assumed: the strict normal crossings condition already makes
\(R\) étale over affine space locally, hence smooth.

### Origin and why it holds

This is the local analysis in step c) of the proof of SGA 1, Exposé XII,
Théorème 5.1 (printed p. 253, PDF p. 269), together with the Riemann
extension argument at the end of the proof of Proposition 5.3 (printed
p. 255, PDF p. 271). The finite normal covering \(R'\) of \(R^{\mathrm{an}}\)
built there extends \(T\), and \(\mathcal A\) is the direct image of its
structure sheaf. That this direct image is locally free is not stated in
SGA 1; it follows from the local models, as follows.

- Near a point \(r\) of \(j(X(\mathbf C))\), take \(V\) evenly covered,
  \(\rho^{-1}(V) = V_1 \sqcup \dots \sqcup V_d\). The indicator functions of
  the sheets \(V_k\) form a basis: on each sheet a bounded holomorphic
  function is the pullback of a holomorphic function on \(V\).
- Near a boundary point \(r\), the étale coordinates of the strict normal
  crossings condition give a polydisc chart \(V \cong \Delta^n\) in which
  \(V \cap j(X(\mathbf C)) = (\Delta^*)^p \times \Delta^{n-p}\), connected
  with fundamental group \(\mathbf Z^p\). The part of \(T\) over it is a
  finite disjoint union of connected finite coverings. Each is the quotient
  of a Kummer covering \(w \mapsto (w_1^{N}, \dots, w_p^{N}, w_{p+1}, \dots,
  w_n)\) of \((\Delta^*)^p \times \Delta^{n-p}\) by a subgroup \(H\) of its
  Galois group \(\mu_N^p\). A bounded holomorphic function on this component
  is an \(H\)-invariant bounded holomorphic function \(f(w)\) on the Kummer
  covering. By the Riemann extension theorem it extends holomorphically
  across \(\{w_1 \cdots w_p = 0\}\). Splitting \(f\) into its isotypic parts
  under \(\mu_N^p\) writes \(f = \sum_b h_b(z)\, w^b\), the sum over the
  exponents \(b \in \{0, \dots, N-1\}^p\) whose character is trivial on
  \(H\), with \(h_b\) holomorphic on \(V\). The monomials \(w^b\), together
  over all components, form the basis. Independence holds because the
  isotypic parts are unique and \(V \cap j(X(\mathbf C))\) is dense in
  \(V\).

## The statement `LocallyFreeBoundedFunctionsAlgebraizationStatement`

Let \(X, R\) be complex schemes with `Smooth X.hom`, `Smooth R.hom` and
`IsProper R.hom`, and `j : X ⟶ R` with `IsStrictNormalCrossingsComplement j`.
Let `π : T ⟶ complexPoints X` be a surjective covering map with finite fibres
such that `HasLocallyFreeBoundedFunctions j π` holds. Then there are
`U : X.left.Etale` with `IsFinite U.hom` and a homeomorphism
`e : ((classicalSiteMap X).obj U).left ≅ T` with
`e.hom ≫ π = ((classicalSiteMap X).obj U).hom`. This is the conclusion of
`NormalCrossingsComplementRiemannExistenceStatement`.

### Origin and why it holds

This is the final paragraph of step c) of the proof of SGA 1, Exposé XII,
Théorème 5.1 (printed p. 253, PDF p. 269), with the extended covering given
by its algebra of functions:

1. The sheaf \(\mathcal A\) is a locally free, hence coherent, sheaf of
   algebras over the holomorphic functions on \(R^{\mathrm{an}}\).
   By GAGA for the proper scheme \(R\) (SGA 1, Exposé XII, Théorème 4.4,
   printed p. 249, PDF p. 265; for projective \(R\), Serre, GAGA, n° 12,
   Théorème 3), \(\mathcal A \cong \mathcal B^{\mathrm{an}}\) for a coherent
   \(\mathcal O_R\)-module \(\mathcal B\), and by full faithfulness the
   multiplication of \(\mathcal A\) comes from an algebra structure on
   \(\mathcal B\). This is Corollaire 4.6 (printed p. 251, PDF p. 267): the
   finite analytic covering \(\operatorname{Specan} \mathcal A\) of
   \(R^{\mathrm{an}}\) comes from the finite \(R\)-scheme
   \(R' = \operatorname{Spec} \mathcal B\).
2. Over \(X\), the fibre of \(\mathcal A\) at a point \(x\) is the algebra of
   functions on the finite fibre \(\pi^{-1}(x)\), so the complex points of
   \(U = R' \times_R X\) over \(x\) correspond to \(\pi^{-1}(x)\), and
   \(U(\mathbf C) \cong T\) over \(X(\mathbf C)\).
3. \(U \to X\) is finite, and its analytification is étale. By
   Proposition 3.1(iii) (printed p. 244, PDF p. 260), \(U\) is étale over
   \(X\).

## The theorem `normalCrossingsComplementRiemannExistence_of_boundedFunctions`

From `NormalCrossingsLocallyFreeBoundedFunctionsStatement` and
`LocallyFreeBoundedFunctionsAlgebraizationStatement` it proves
`NormalCrossingsComplementRiemannExistenceStatement`.

Proof. Given \(X\), \(R\), \(j\) and a surjective covering map \(\pi\) with
finite fibres as in `NormalCrossingsComplementRiemannExistenceStatement`,
the first statement gives `HasLocallyFreeBoundedFunctions j π`. The second
statement, applied to the same data and this hypothesis, gives the finite
étale \(U\) and the homeomorphism \(e\).

## Sources

- SGA 1, Exposé XII: literature ID `sga1-arxiv-math-0206203v2`, SHA-256
  `8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`.
  Théorème et définition 1.1 (the analytic space associated with a scheme
  locally of finite type over \(\mathbf C\)) is on printed pp. 239–240 (PDF
  pp. 255–256). Proposition 3.1 is on printed p. 244 (PDF p. 260); Théorème 4.4 on printed
  p. 249 (PDF p. 265); Corollaire 4.6, §5.0 (finite coverings of analytic
  spaces) and Théorème 5.1 on printed p. 251 (PDF p. 267); step c) of the
  proof of Théorème 5.1 on printed p. 253 (PDF p. 269); Proposition 5.3 on
  printed pp. 254–255 (PDF pp. 270–271).
- J.-P. Serre, *Géométrie algébrique et géométrie analytique*, Ann. Inst.
  Fourier 6 (1956): literature ID `serre-1956-gaga`, SHA-256
  `9898f985dd6932496e26450bfe0beca8655a937032f545b97cebd88d1bc8eb98`.
  Holomorphic functions on analytic subsets of \(\mathbf C^N\) are in n° 1
  (printed p. 3, PDF p. 4), analytic spaces in n° 2 (printed p. 4, PDF
  p. 5), and the analytic space associated with an algebraic variety in n° 5
  (printed pp. 7–9, PDF pp. 8–10): Proposition 2 on printed p. 8 (PDF p. 9)
  constructs it from algebraic charts, and the remark continuing on printed
  p. 9 (PDF p. 10) describes it through regular functions. Théorème 3 of
  n° 12 is on printed p. 20 (PDF p. 21).
