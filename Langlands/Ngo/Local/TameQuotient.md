# The tame quotient for the geometric disc

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math.
IHÉS 111 (2010), (3.7.3) and the following paragraph on printed p. 47,
and §5.7, printed p. 102. The source is `ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

## Kummer description

For a field `K` put \(F=K((t))\). `GeometricClosure K` is its separable
closure and `Inertia K` the Galois group over `F` with the Krull topology.
The term inertia refers to the case of algebraically closed `K`, as in the
geometric disc on p. 102. In particular one can take the algebraic closure
of the finite field of definition. The definitions of the group and its
quotient make sense over any `K`.

`parameter K` is the image of the power series variable, and `constantMap K`
is the inclusion through `F`. The elements of `wildInertia K` fix every
root of \(X^n-t\) for every integer \(n\) nonzero in `K`. This subgroup
is normal since each such set of roots is Galois stable. `TameInertia K`
is the quotient by this kernel with its quotient topology, and
`tameProjection K` is the quotient homomorphism. This defines the tame
quotient by restriction to the union of the Kummer covers. Showing that
finite prime-to-characteristic representations factor through it is a
separate assertion.

## Generator with a prescribed finite level

`ActsBy K σ n ζ` requires \(\sigma(x)=\zeta x\) for **all** roots of
\(X^n-t\) in the separable closure. `TameGeneratorStatement` takes `K`
algebraically closed, `m` nonzero in `K`, and a primitive `m`-th root
`ζ` in `K`. It asks for a single Galois element `σ` whose image generates
a dense cyclic subgroup of the tame quotient. At every divisor `d` of `m`
it must act by \(\zeta^{m/d}\). At every level `n` nonzero in `K` it
must act by some primitive `n`-th root in `K`.

This is a derived precise form of the choice on p. 102. One can prescribe
the generator at a finite level because primitive roots lift along the
power maps between levels. At a common multiple the Eisenstein binomial
has conjugate roots and the required action restricts to the smaller
levels. Compactness then permits compatible choices at all levels. Density
expresses generation on all finite sets of these roots. The module defines
the quotient and states the generator assertion.
