# Finite étale orbit covers for a discrete monodromy action

Let `s : Spec Ω ⟶ S` be a field-valued point of a scheme, and let `hs` be a
witness that, for every finite étale cover of `S`, the set of lifts of `s` to
the cover is finite. The group in question is `FundamentalGroup s hs`, the
automorphism group of the functor sending a finite étale cover of `S` to its
finite set of lifts of `s`. When `S` is connected and locally noetherian and
`Ω` is algebraically closed, this is the étale fundamental group of `S` based
at the geometric point `s`. For other field-valued points the same
automorphism group is used without that interpretation. There is no base
change to an algebraic closure of a ground field. A
`DiscreteActionRealization s hs X` of an action of this group on a type `X`
is a family of finite étale covers of `S` with an equivariant bijection from
the disjoint union of their sets of lifts of `s` to `X`.

`DiscreteActionRealization.ofOpenStabilizers` constructs a realization when
`S` is connected and locally noetherian, `Ω` is algebraically closed, the
finite-fibre witness `hs` is given, and every stabilizer of the action is
open. The action is then continuous for the discrete topology on `X`. Each
orbit is finite as a continuous image of the compact fundamental group in a
discrete space. The geometric continuous-action equivalence realizes each
orbit by a finite étale cover, and the disjoint union of the sets of lifts of
`s` to these covers recovers the original action.

For a realization `R`, `over` is the disjoint union of the covers as a scheme
over the base. `homSumEquiv` applies to a connected test scheme over `S`.
Connectedness factors a morphism from the test to this disjoint union
through a unique summand, using `CoproductFactor.ofConnected` and uniqueness
of the factorization.

`pointEquiv` takes a second field-valued point `t` of `S`, a finiteness
witness `ht` for the lifts of `t`, and a supplied isomorphism `p` from the
functor of lifts of `s` to the functor of lifts of `t`. It identifies the
morphisms over `S` from the point `t` to the disjoint union with `X`. A
morphism into the summand of index `j` is a lift of `t` to that cover. The
inverse component of `p` at the cover moves it to a lift of `s`, and the
bijection of `R` sends the result to `X`. `pointEquiv_joinHom` records this formula on each
individual cover.
