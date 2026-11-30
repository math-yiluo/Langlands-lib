# Section actions on the test objects of a semilinear analytic action

Let `G` be a group with a topology and `X : SemilinearGSpace G`, a
Hausdorff object of `SpaceOverField` with an action of `G` satisfying the
affinoid tests of `IsContinuousSemilinearAction`. No compatibility of the
topology of `G` with its group structure is used.

`semilinearToTwisted` forgets the action on the domain of an equivariant
test arrow and sends each equivariant triangle to a morphism with trivial
twist. The action used by `semilinearNaturalAction` on each test object
is `twistedAction` for the identity homomorphism of the acting group.
Equivariance of the triangle gives commutation with the endomorphisms.
Consequently, the induced action on sections uses pullback along the
analytic automorphism for the inverse group element.

`semilinearGSpaceActionLift` regards the action on the entire domain as
a lift on the open subgroup equal to the whole group. Continuity of its
affinoid-domain tests follows by precomposition with the continuous
subgroup inclusion.

This is the section action in Berkovich, *Étale equivariant sheaves on
p-adic analytic spaces*, retained `Equish_1996` manuscript, §1.4 and
the proof of Theorem 1.4.2, A.4 and B.2, printed and PDF pp. 7–9.
It gives the natural action used to evaluate the presheaf of invariant
sections on an equivariant test object. Section 1.1, pp. 1–2, allows
the automorphisms to act on the coefficient field; there the spaces are
Hausdorff and the groups are topological groups acting continuously.

Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
