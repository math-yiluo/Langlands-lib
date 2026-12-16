# Coordinates for the frame functor

`GLFrame.Coordinates P` records a commutative `R`-algebra `A` which is
faithfully flat and of finite presentation over `R`, together with bijections

\[
 \operatorname{Hom}_{R\text{-alg}}(A,S) \simeq
 \operatorname{Isom}_S(S^r,S\otimes_R P.M)
\]

natural in every `R`-algebra `S`. On the right the change of test algebra is
`restrictAlg`, using scalar extension and the tensor product comparison.
`RepresentationStatement` asserts that such coordinates exist for every finite
projective `P` of constant stalk rank `r`, over any commutative ring.

This is an internal affine representability statement. Its mathematical origin
is the description of an isomorphism by a pair of mutually inverse linear maps.
One may present a finite projective as a summand of a finite free module and
write the two inverse conditions with the corresponding idempotent. On opens
trivializing the summand the functor is that of invertible matrices, which
explains the fppf condition. The statement does not require the module to
come with a splitting or a trivializing cover. This file states the existence
of coordinates and does not construct the scheme action.
