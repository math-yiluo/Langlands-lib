# Disjoint unions and descent over a common field embedding

Let \(K\) be a complete non-Archimedean field and \(A_j\) a family of analytic
spaces over \(K\), indexed in a universe accommodated by the spaces and their
chart indices. `fixedFieldCofan` constructs their disjoint union in the
compatible analytic fibre. It applies the saturation equivalence, forms the
actual analytic disjoint union there, and transports the cofan back along the
equivalence. `fixedFieldCofanIsColimit` uses the universal property in the
saturated category and full faithfulness to prove the coproduct property.

For a space \(Y\) over a complete non-Archimedean field \(L\), let
\(e:L\to K\) be an isometric embedding. Suppose \(f_j:A_j\to Y\) are
varying-field analytic arrows with field map \(e\). The Cartesian projection
\(Y_K\to Y\) factors each \(f_j\) through an identity-field arrow to \(Y_K\).
`fixedFieldUnionDesc` descends those arrows in the fibre over \(K\) and
composes the descended arrow with the projection. The result has field
map \(e\) and restricts to \(f_j\) on each component. For uniqueness over
\(e\), factor through the same Cartesian projection. Precomposition by a
component inclusion commutes with this factorization, so the coproduct
property in the fixed fibre gives equality of the two factors.

This relative disjoint-union property is the descent used when the component
maps in Berkovich's coset-copy construction have a common field embedding.
See Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*,
unfinished 1995–1996 manuscript, §1.1, pp. 1–2, especially Construction 1.1.2
on printed and PDF p. 2. The retained folder has literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`
and SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`.
Its PDF member, `Berkovich--Etale equivariant sheaves on p-adic analytic spaces (unfinished manuscript)--1996.pdf`,
has SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
