# Classical inverse image commutes with étale restriction

Let \(X\) be a scheme locally of finite type over \(\operatorname{Spec}\mathbf C\),
let \(U\to X\) be an object of its small étale site, regarded as the complex
scheme \(U\to X\to\operatorname{Spec}\mathbf C\), and let \(R\) be a
commutative ring. Coefficients are sheaves of \(R\)-modules. `inverseImage`
is the classical inverse image from étale sheaves on \(X\) to sheaves on the
complex point space \(X(\mathbf C)\), left adjoint to the classical direct
image `directImage`.

## Declarations

* `classicalSiteMapBaseChangeIso X U` specializes
  `classicalSiteMapBaseChangeIsoOf` to the structure morphism \(U\to X\). It
  identifies, naturally in an étale \(V\to X\), the complex points of the
  algebraic base change \(V\times_X U\to U\) with the topological base
  change of the local homeomorphism \(V(\mathbf C)\to X(\mathbf C)\) along
  \(U(\mathbf C)\to X(\mathbf C)\).
* `inverseImageRestrictionIso X U R` is a natural isomorphism
  \[
  \bigl(\mathcal F\mapsto (\mathcal F^{\mathrm{an}})|_{U(\mathbf C)}\bigr)
  \;\cong\;
  \bigl(\mathcal F\mapsto (\mathcal F|_U)^{\mathrm{an}}\bigr)
  \]
  of functors from étale \(R\)-module sheaves on \(X\) to sheaves on
  \(U(\mathbf C)\). On the left, `restrictToEtaleObject` is restriction along
  the local homeomorphism \(U(\mathbf C)\to X(\mathbf C)\). On the right,
  `Langlands.Geometry.EtalePullback.restriction` is restriction along the
  étale morphism \(U\to X\), followed by `inverseImage` for \(U\).
* `inverseImageConstantSheafIso X R` is a natural isomorphism between the
  étale constant sheaf functor followed by `inverseImage`, and the constant
  sheaf functor on the open sets of \(X(\mathbf C)\), both from
  \(R\)-modules.

## Proof

For `inverseImageRestrictionIso`, the four direct image functors fit in a
square. Direct image along \(U(\mathbf C)\to X(\mathbf C)\), followed by
classical direct image for \(X\), is pushforward along the composite site
functor \(V\mapsto (V(\mathbf C)\times_{X(\mathbf C)}U(\mathbf C))\). Classical
direct image for \(U\), followed by the étale direct image along \(U\to X\)
(`Langlands.Geometry.EtaleDirectImage.directImage`), is pushforward along
\(V\mapsto (V\times_X U)(\mathbf C)\). The isomorphism
`classicalSiteMapBaseChangeIso` between the two site functors therefore gives
an isomorphism of the two composite direct images, after cancelling the
equivalence between sheaves on the open sets and on the local-homeomorphism
site of \(X(\mathbf C)\). The two restriction functors are left adjoint to
these direct images (`TopCat.LocalHomeomorphOver.restrictionPushforwardAdjunction`
and `Langlands.Geometry.EtaleInverseImage.restrictionGeometricAdjunction`), and
`inverseImage` is left adjoint to `directImage`. Uniqueness of left adjoints
gives the isomorphism.

For `inverseImageConstantSheafIso`, the étale constant sheaf functor is left
adjoint to étale global sections, so the composite with `inverseImage` is
left adjoint to classical direct image followed by étale global sections.
`directImageSectionsIso` identifies that composite with ordinary global
sections on \(X(\mathbf C)\), whose left adjoint is the constant sheaf functor
on the open sets (the whole space is terminal). Uniqueness of left adjoints
again gives the isomorphism. In particular an étale-local trivialization of a
coefficient sheaf over \(U\) gives a trivialization of its classical inverse
image over the local homeomorphism \(U(\mathbf C)\to X(\mathbf C)\).

## Source

These are the compatibilities of the morphism from the classical site of
\(X(\mathbf C)\) to the small étale site of \(X\) used in the proof of Artin's
comparison theorem in J. S. Milne, *Étale Cohomology* (1980), III §3,
discussion after Lemma 3.14, printed p. 118 (PDF p. 132,
`milne-1980-etale-cohomology`). The proofs here are the formal arguments by
uniqueness of adjoints described above.

`directImageBaseChangeIso` is the right-adjoint base-change comparison used by `inverseImageRestrictionIso`.
