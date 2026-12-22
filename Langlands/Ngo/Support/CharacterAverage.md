# Realizing one character on the geometric complex

In the discussion of Proposition 7.2.3 on printed p. 114 of *Le lemme
fondamental pour les algèbres de Lie*, Ngô uses a summand of the
direct image that realizes a given character on cohomology.
`CharacterAverageStatement` gives a sufficient lifting condition for
one character at a time.

Let a finite abelian group `Γ` act on all perverse cohomologies of
the geometric complex `A` and on its ordinary cohomology of degree
`2d`. Suppose for each `g` there is a single endomorphism `φ g` of
`A` inducing these actions. The group relations are imposed on the
cohomology objects. For a character `κ` form the endomorphism

$$
e=\sum_{g\in\Gamma} |\Gamma|^{-1}\kappa(g)^{-1}\varphi(g).
$$

Scalars come by monoidal pullback from the geometric point as in
`supportScalar`. For some positive `N`, the endomorphism
`1−(1−e^N)^N` is the projector of a geometric retract `B` of `A`.
Its perverse cohomology objects and its ordinary cohomology of
degree `2d` are largest `κ`-summands in the sense of
`IsCharacterPiece`, including factorization of all eigenmaps.
This supplies `CharacterRealization` for `sameCharacterSupport`.

The existence and geometric origin of the lifted operators are
separate inputs. The result makes no assertion of arithmetic descent
or of simultaneous choices for different characters.
