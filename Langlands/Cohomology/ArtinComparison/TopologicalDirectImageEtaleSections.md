# Evaluation of ordinary direct image on étale objects

Let \(f : X \to S\) be a morphism of complex schemes locally of finite type
and \(R\) a commutative ring. Write \(D\) for the ordinary direct image of
sheaves of \(R\)-modules along the continuous map \(f(\mathbf C)\) of complex
points, and \(E\) for the base change functor `etaleObjectPullback f.left`
from étale objects of \(S\) to étale objects of \(X\).

- `ordinaryPushforward_additive` and
  `ordinaryPushforward_preservesInjectiveObjects`: \(D\) is additive and
  preserves injective objects, being a right adjoint of the exact ordinary
  inverse image.
- `classicalDirectImageCompIso S X f R`: the classical direct image to the
  small étale site of \(S\) after \(D\) is isomorphic to the classical direct
  image to the small étale site of \(X\) followed by the étale direct image
  along \(f\). It combines `ClassicalSiteBaseChange` (complex points of an
  étale base change are the topological base change) with
  `sitePushforwardIsoOrdinary`.
- `ordinaryPushforwardSectionsOnEtaleObjectIso S X f R U`: sections of
  \(D(F)\) over \(U(\mathbf C)\), for an étale object \(U\) of \(S\), are the
  sections of \(F\) over the complex points of the base change
  \(E(U) = X \times_S U\). `ordinaryPushforwardSectionsOnEtaleObjectIso_spatial`
  proves compatibility with restriction along \(V \to U\).
- `ordinaryDirectImageResolution S X f R F` is \(D\) applied to the chosen
  injective resolution of a sheaf \(F\) on \(X(\mathbf C)\);
  `ordinaryDirectImageResolution_injective` proves that its terms are
  injective. Its homology computes the higher direct images \(R^qD(F)\).
- `ordinaryDirectImageResolutionEvaluationIso S X f R F q U` identifies
  the \(q\)-th cohomology of the sections of this complex over \(U\) with
  \(H^q(E(U)(\mathbf C), F)\), computed as derived sections of \(F\) over the
  étale object \(E(U)\). `ordinaryDirectImageResolutionEvaluationIso_spatial`
  proves compatibility with restriction maps.

These identifications let the edge sequence of `EtaleObjectEdgeSequence`,
applied to the direct-imaged resolution, describe the cohomology of the
total space over étale neighborhoods in the base.
