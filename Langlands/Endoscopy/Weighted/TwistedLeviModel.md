# An integral Levi model for a twisted hyperspecial coset

Waldspurger, *À propos du lemme fondamental pondéré tordu*, Lemmas 1.8
and 1.12 (pp. 112–113, 119) and §2.1 (pp. 120–122), chooses an origin
in the twisted hyperspecial coset that preserves the parabolic and its
Levi. The pinned automorphism is obtained by composing the origin action
with an inner automorphism over the maximal unramified extension.

`TwistedLeviModel B U m` records the part of this setup used to define
heights on rational points. Here `B` is the bitorsor on the points of
the ambient group, `U` is a twisted unit with a specified origin, and
`m` is a morphism from the Levi to the ambient group over the local
field. The field has characteristic zero and the ambient group satisfies
`WaldspurgerGroupBound`. Two reductive integral models realize the level
of `U` and its inverse image under `m`. The morphism extends integrally
through a relative parabolic and its Levi. The automorphism induced by
the origin preserves these maps, with compatible automorphisms of the
integral models and the parabolic.

`PinnedTwistCorrection` uses the split pinning over the inertia fixed
field. Its torus maps into the Levi. For the origin action \(\delta\)
the equation is \(\theta=\operatorname{Int}(t)\circ\delta\) after base
change. The automorphism \(\theta\) extends integrally, respects the
pinning after base change, and has finite order. No finite-order
condition is imposed on \(\delta\). Only the image of the correcting
point in the torus is used, with integrality measured in the ambient
model. The data do not specify an integral lift to the simply connected
cover, descent of the pinning, a character, or endoscopic data. Existence
of such models is a separate question.

`leviAction` takes rational points of the Levi automorphism. The identity
`twist` follows by evaluating the commutative square for `m` on a
rational point and identifying the ambient action with that of the
origin of `U`.
