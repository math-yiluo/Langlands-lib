# Lattices on the reduced affine Springer fibre

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.4, Proposition
3.4.1 and its proof (printed p. 43), chooses an arbitrary lift of the
maximal free quotient of the Picard component group. Here the disc is
split and the intended coefficient field `K` is algebraically closed.

For a presentation `P` of the local Picard functor, `IsComponentLift`
requires a retraction onto the proposed lattice. Two points have the same
image exactly when their classes in the component group agree after
raising both to some common positive power. This expresses equality
modulo torsion. In the application the target is finitely generated,
commutative and torsion-free. The retraction condition allows every
homomorphic choice of lift.

`HasSpringerTruncation` asks that translates of one stage of `M` cover
all `K`-points of the affine Springer fibre. This is the pointwise
boundedness used in truncating the fibre. It makes no assertion of
scheme-theoretic surjectivity over general coefficient rings.

For a scheme reduction `R`, `ReducedLatticeAction` gives an étale group
scheme with the specified group of `K`-points. Over an algebraically
closed field this models a discrete group. On every affine test, each
constant lattice element acts through the specified Picard translation
after inclusion in the Springer functor. `HasProjectiveLatticeQuotient`
asks for such an action and a map from the reduction to a projective
scheme realizing the fppf sheaf quotient. This separates projective
representability from coverage by translates of a bounded stage.
