# The two Hecke characters at the Weyl fixed point

`IsHeckePair V z` means that $z$ is the ordered pair of finite uniformizer values of two global Hecke characters at every place outside $V$. This refers to the chosen uniformizer at each place and allows ramified characters.

`HasOutsideType.unique` proves uniqueness of the parameter assignment on a nonzero section. Evaluate the two local transformation laws at a point where the section does not vanish. The multipliers agree on the Borel. On the diagonal matrix having the uniformizer in position $i$ and one in the other position, cancellation of the common half-modulus identifies the $i$-th parameters.

For a Levi inducing character, restriction to either diagonal idèle gives a continuous character trivial on the principal idèles by `continuous_diagonalLevi` and `diagonalLevi_rational`. It therefore descends to a Hecke character. `IsInducingCharacter.heckePair` uses the triviality of the parameter twist at zero to compute the two values directly.

`heckePair_at_empty` applies these facts at the empty standard index of the rank-two general linear group. The Levi eigenform and its split component and left invariance properties give an inducing character. Its computed outside parameters agree with the prescribed ones by uniqueness, since the eigenform is assumed nonzero.
