# Semilinear restriction to an affinoid probe

Let \(U\) be a presented affinoid domain of an analytic space \(X\).
If a varying-field analytic automorphism of \(X\) preserves the image of
\(U\), `SemilinearAffinoidProbe.restriction` gives its unique automorphism
of \(U\) over the same coefficient automorphism. The declarations
`restriction_comm` and `fieldMap_restriction` identify the analytic square
and the coefficient map, respectively.

The analytic component of the automorphism maps the image of \(U\) into
its scalar extension. Projection on points along an isometric field
isomorphism is a homeomorphism, so this image condition follows from
invariance of \(U\) in \(X\). The scalar extension of the domain is still
an affinoid domain. Its universal property gives the restricted
morphism in the analytic fibre. The inverse ambient automorphism gives
the reverse restriction, and monicity of the probe inclusion gives
both inverse identities and `restriction_unique`.

The unit comparisons for scalar extension also give
`homMk_comp_fixedField` and `fixedField_comp_homMk`. They compute the
analytic component of composition with a fixed-field arrow on either
side of a varying-field arrow. The first formula extends the fixed-field
map along the indicated coefficient embedding.

This construction gives the induced morphism on a stabilized domain
used in Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*,
retained `Equish_1996` manuscript, §1.1, printed and PDF pp. 1–2.
Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
