# Comparing solutions of a GL cocycle

`GLFrame.RecognitionStatement` fixes a faithfully flat `R`-algebra `A`, a
`GLFrame.Cocycle A r` and two solutions on finite projective modules `P` and
`Q` of constant rank `r`. It asserts there is a unique `R`-linear isomorphism
`e : P ⟶ Q` carrying the first system of frames to the second. The condition
uses `mapFrame e` on every test algebra `S` and every `R`-algebra map `A → S`.

This internal statement specializes descent of isomorphisms of modules. Over
`A` the only possible map is the second frame composed with the inverse of
the first, evaluated at the identity of `A`. The two changes of basis cancel
on double overlaps because the frames transform by the same inverse matrix.
This explains why the hypothesis uses a common cocycle. The conclusion
concerns uniqueness of an arrow preserving the given frames. It imposes no
uniqueness on isomorphisms between the underlying modules without their frames.
This file gives the statement.
