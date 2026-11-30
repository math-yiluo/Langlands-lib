# Prime-to-characteristic torsion in smooth connected affine commutative groups

For a smooth connected affine commutative group of dimension `d` over an
algebraically closed field, the number of `n`-torsion points is at most
`n ^ d` whenever `n` is invertible in the field. This is the affine part of
the torsion growth argument in Bosch, Lütkebohmert and Raynaud,
*Néron Models* (1990), §7.3, printed p. 178 and §7.4, Theorem 5.

The Library theorem `nilpotentPerfectFieldProduct` splits the group as the product
of a smooth connected unipotent group and a torus. The torus splits over the
algebraically closed field. In a faithful representation of the unipotent
factor, an element killed by `n` is semisimple since `X ^ n - 1` is separable.
The difference from the identity is both semisimple and nilpotent, so it is
zero. The torsion therefore injects into families of `n`th roots of unity
indexed by the split torus coordinates.

The torus includes as a closed subscheme through the identity of the
unipotent factor. Its Lie dimension is the number of split coordinates.
The Lie dimension bound, monotonicity of Krull dimension for this inclusion,
and the smooth dimension bound put this number at most `d`. The roots of
unity count then gives the asserted bound. The registered source for the
reduction argument is `bosch-lutkebohmert-raynaud-1990-neron-models`, SHA-256
`16d0701b4192ae9db91d083c1df69c0492b00a994aee7bcb0abca365d859d529`.
