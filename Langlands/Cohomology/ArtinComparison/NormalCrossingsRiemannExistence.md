# Riemann existence through normal crossings compactifications

The module `Langlands.Cohomology.ArtinComparison.NormalCrossingsRiemannExistence`
contains one proposition-valued definition,
`NormalCrossingsComplementRiemannExistenceStatement`, and one theorem,
`affineRiemannExistence_of_normalCrossings`. The theorem derives
`AffineRiemannExistenceStatement` (in
`Langlands.Cohomology.ArtinComparison.ConstantEffacementDegreeOne`) from
`NormalCrossingsComplementRiemannExistenceStatement` and
`Langlands.AlgebraicGeometry.SmoothAffineNormalCrossingsCompactificationStatement`.
This file states `NormalCrossingsComplementRiemannExistenceStatement` and does
not prove it.

## The statement `NormalCrossingsComplementRiemannExistenceStatement`

Let `X R : Over (Spec (.of ℂ))` be complex schemes with `Smooth X.hom`,
`Smooth R.hom` and `IsProper R.hom`. Let `j : X ⟶ R` be a morphism over
\(\mathbf C\) with `IsStrictNormalCrossingsComplement j`: an open immersion
whose image is the complement of a strict normal crossings divisor, in the
sense explained in `Langlands.AlgebraicGeometry.NormalCrossingsComplement`.
Let `T : TopCat` and let `π : T ⟶ complexPoints X` be a covering map that is
surjective and has finite fibres. Here `complexPoints X` is
\(X(\mathbf C)\) with its ordinary topology. Then there are
`U : X.left.Etale` with `IsFinite U.hom` and a homeomorphism
`e : ((classicalSiteMap X).obj U).left ≅ T` with
`e.hom ≫ π = ((classicalSiteMap X).obj U).hom`. In words, \(U\) is a finite
étale \(X\)-scheme, and \(e : U(\mathbf C) \cong T\) identifies \(\pi\) with the
map \(U(\mathbf C) \to X(\mathbf C)\).

The conclusion is the same as that of `AffineRiemannExistenceStatement`. That
statement assumes `IsAffine X.left`; this one assumes instead that \(X\) is
the complement of a strict normal crossings divisor in a smooth proper complex
scheme \(R\). The hypothesis `Smooth X.hom` follows from `Smooth R.hom`, since
\(j\) is an open immersion. It is kept so that the hypotheses on \(X\) match
those of `AffineRiemannExistenceStatement`. The scheme \(X\) is of finite
type over \(\mathbf C\): it is isomorphic to an open subscheme of \(R\), which
is of finite type over \(\mathbf C\) and Noetherian.
Its image is dense in \(R\): locally the boundary is a union of hypersurfaces
\(V(v_i)\), each étale over a coordinate hyperplane of \(\mathbf A^n\) and so
nowhere dense. The scheme \(X\) need not be connected.

### Relation to SGA 1, Exposé XII, Théorème 5.1

SGA 1, Exposé XII, Théorème 5.1 (« Théorème d'existence de Riemann »,
printed p. 251, PDF p. 267) says the following. For a \(\mathbf C\)-scheme
\(X\) locally of finite type, \(X' \mapsto X'^{\mathrm{an}}\) is an equivalence
from finite étale coverings of \(X\) to finite étale coverings of
\(X^{\mathrm{an}}\). Part 2) of the proof, essential surjectivity, reduces to
the case of an affine regular \(X\). Step c) (printed p. 253, PDF p. 269)
treats that case in the situation of this statement:

1. Resolution of singularities gives a regular \(R\), projective over a
   projective compactification of \(X\), with \(R \setminus X\) a normal
   crossings divisor.
2. Each point of \(R^{\mathrm{an}} \setminus X^{\mathrm{an}}\) has an open
   neighbourhood \(V\) isomorphic to a ball in \(\mathbf C^n\), with
   \(V \setminus X^{\mathrm{an}} = \{z_1 \cdots z_p = 0\}\) for some
   \(0 \le p \le n\). The open set \(U = V \cap X^{\mathrm{an}}\) is connected,
   with fundamental group \(\mathbf Z^p\). A connected finite étale covering of
   \(U\) is the quotient of a Kummer covering
   \(U'' = U[T_1, \dots, T_p]/(T_1^{n_1} - z_1, \dots, T_p^{n_p} - z_p)\),
   with all \(n_i > 0\), by a subgroup \(H\) of its Galois group
   \(\mathbf Z/n_1 \times \cdots \times \mathbf Z/n_p\). The same equations
   define a regular covering \(V''\) of \(V\) on which \(H\) acts, and
   \(V''/H\) is a finite normal covering of \(V\) extending the connected
   covering. SGA 1 states this quotient description for every étale covering
   of \(U\); it holds for connected ones. A finite étale covering of \(U\)
   that is not connected, such as the trivial covering with two sheets, is the
   disjoint union of finitely many connected finite étale coverings of \(U\).
   The disjoint union of their extensions is a finite normal covering of
   \(V\) extending it.
3. By Proposition 5.3 (printed p. 254, PDF p. 270), the extension of a finite
   covering of \(X^{\mathrm{an}}\) to a finite normal covering of
   \(R^{\mathrm{an}}\) is unique. Hence the local extensions of step 2 glue to
   a finite normal covering of \(R^{\mathrm{an}}\).
4. By Corollaire 4.6 (printed p. 251, PDF p. 267), GAGA for finite coverings
   of a proper \(\mathbf C\)-scheme, this covering comes from a finite
   \(R\)-scheme. Its restriction to \(X\) is étale by Proposition 3.1(iii)
   (printed p. 244, PDF p. 260).

`NormalCrossingsComplementRiemannExistenceStatement` is the conclusion of
steps 2–4 for complements of strict normal crossings divisors. Steps 2–4 use
only that \(R\) is proper and that \(R \setminus X\) is a normal crossings
divisor. The statement differs from Théorème 5.1 in three ways:

- It is restricted to such complements, with smooth \(X\).
- The boundary is assumed to be a strict normal crossings divisor. This is
  stronger than SGA 1's hypothesis, so the statement is a special case.
- The covering is a topological covering map with finite fibres, onto
  \(X(\mathbf C)\), rather than a finite étale analytic covering. A
  topological covering of the complex manifold \(X(\mathbf C)\) has a unique
  complex structure making the projection locally biholomorphic, which turns
  it into a finite étale analytic covering. Surjectivity of \(\pi\) gives
  nonempty fibres; the degree may differ between connected components of
  \(X(\mathbf C)\).

Since \(X\) is of finite type over \(\mathbf C\), the statement is a special
case of Théorème 5.1 together with this translation between topological and
analytic coverings.

## The theorem `affineRiemannExistence_of_normalCrossings`

`affineRiemannExistence_of_normalCrossings` proves
`AffineRiemannExistenceStatement` from
`SmoothAffineNormalCrossingsCompactificationStatement` and
`NormalCrossingsComplementRiemannExistenceStatement`.

Proof. Let \(X\) be a smooth affine complex scheme and \(\pi : T \to
X(\mathbf C)\) a surjective covering map with finite fibres.
`SmoothAffineNormalCrossingsCompactificationStatement` gives a smooth proper
complex scheme \(R\), with its `Smooth` and `IsProper` instances, and
\(j : X \to R\) with `IsStrictNormalCrossingsComplement j`.
`NormalCrossingsComplementRiemannExistenceStatement`, applied to \(X\),
\(R\), \(j\) and \(\pi\), gives the finite étale \(U\) and the homeomorphism
\(e\). Its conclusion is the conclusion of `AffineRiemannExistenceStatement`
word for word.

This is the reduction of SGA 1 XII 5.1, step c): compactify the affine
regular \(X\) with normal crossings boundary, then extend and algebraize
coverings on the compactification.

## Sources

- SGA 1, Exposé XII: literature ID `sga1-arxiv-math-0206203v2`, SHA-256
  `8e64218d356456c534eebf996940f0f957e43b54f1a080241debe12cbaf60d3c`.
  Proposition 3.1 is on printed p. 244 (PDF p. 260). Corollaire 4.6 and
  Théorème 5.1 are on printed p. 251 (PDF p. 267). Step c) of the proof of
  Théorème 5.1 is on printed p. 253 (PDF p. 269), and Proposition 5.3 is on
  printed p. 254 (PDF p. 270).
- For the compactification and the notion of strict normal crossings, see
  the sources of `Langlands.AlgebraicGeometry.NormalCrossingsComplement`.
