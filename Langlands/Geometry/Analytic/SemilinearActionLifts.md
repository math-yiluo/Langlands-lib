# Lifts of semilinear analytic actions

`SemilinearActionLift ρ f` consists of an open subgroup, an action on the
domain of the analytic arrow `f`, the affinoid continuity tests for that
action, and equivariance of `f` for the given action `ρ` on the codomain.
The automorphisms and equivariance squares are in `SpaceOverField`.
Restriction to a smaller open subgroup pulls back the neighbourhoods
in the continuity tests. `AgreeOn` compares two lifts as actual analytic
automorphisms, including their field components. Agreement on a common open
subgroup preserves discreteness of a section by intersecting that subgroup
with one that fixes the section.

The construction `twistedAction` turns an action on a test arrow into
twisted endomorphisms. A group element acts on sections by restriction
along the analytic map for its inverse, with the matching inverse twist.
Composition of these arrows gives a left action on sections.
`semilinearLiftSystem` uses this construction for the lifts on test
objects satisfying a given geometric condition. Its admissible actions
have the corresponding twists on the base.

Berkovich, *Étale equivariant sheaves on p-adic analytic spaces*, retained
`Equish_1996` manuscript, §1.1, printed and PDF pp. 1–2, allows
semilinear analytic automorphisms. Section 1.4, p. 7, uses restriction of
lifts to open subgroups and discusses their actions on sections. The
continuity predicate used here tests affinoid domains. The existence and
agreement of lifts on compact quasi-étale objects require geometric
results beyond these constructions.
Literature ID
`provided-7bb3903652336bd799aad8853b8efd7ff3bcc0c7652745417f4745a14ac08e90`,
folder SHA-256 `e046cadfb9dcec4b0cf6624f80d6316bf532416153b82023f5100bd1ab0726cd`,
PDF SHA-256 `91567a75866a27cbe6690b6f075693df5afaa02524223d94d52ea37d77bb6637`.
