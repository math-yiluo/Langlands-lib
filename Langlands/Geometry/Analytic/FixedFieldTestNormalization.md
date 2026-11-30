# Normalizing varying-field étale and quasi-étale tests

`exists_fixedFieldRepresentative` takes an isomorphism of analytic arrows
from a fixed-field map \(g:A\to B\) over \(K\) to a varying-field map
\(f:Y\to X\). It constructs a representative of \(f\) over the field of
\(X\). Use the coefficient embedding \(K\to k_X\) of the inverse right
isomorphism to extend \(g\). The Cartesian projection from the extension of
\(B\), followed by the given right isomorphism, has identity coefficient
map and therefore induces an isomorphism in the fibre over \(k_X\).
Naturality of the Cartesian projections gives the required square for the
extended map postcomposed with this isomorphism. The left comparison is
an isomorphism in the varying-field category, and has an underlying
homeomorphism via `underlyingSpaceFunctor`.

`exists_fixedFieldEtaleRepresentative` and
`exists_fixedFieldQuasiEtaleRepresentative` apply the construction to the
witnesses of `varyingFieldEtale` and `varyingFieldQuasiEtale`.
They use `GroundFieldExtensionEtaleStatement` to transport the relevant
property to the extension and use its invariance under isomorphism for
the final postcomposition. The representatives are taken in the compatible
atlas presentation with their properties read on the saturated images.

## Sources

- Berkovich, *Étale cohomology for non-Archimedean analytic spaces*
  (1993), §1.4, printed p. 30 (PDF p. 27), gives the varying-field
  category using scalar extension. Corollary 3.3.8, printed p. 63
  (PDF p. 60), gives preservation of étale maps under ground-field
  extension. Literature ID `berkovich-1993-etale-cohomology`, SHA-256
  `06b42aca1c8f237e607d2cf1f15a41fdc9718324a4dc9fd5bce66574254bb91c`.
- Berkovich, *Vanishing cycles for formal schemes* (1994), §3,
  Lemma 3.1(i), printed p. 544 (PDF p. 6), gives the same
  preservation for quasi-étale maps. Literature ID
  `berkovich-1994-vanishing-cycles-formal-schemes`, SHA-256
  `f4f7bc00cc46a0a5f72a69d7bbb220bce1d3ed9fd465aeda629f37dfc054bed1`.
- Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*
  (1996 manuscript), §§1.1–1.2, printed and PDF pp. 1 and 3, uses
  the fixed-field fibre and the two kinds of test arrows. Literature ID
  `provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
  folder SHA-256
  `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
  PDF SHA-256
  `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
