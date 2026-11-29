# Central characters of cyclically stable cuspidal realizations

`CyclicStableCentralCharacterNormStatement`, proved by
`cyclicStableCentralCharacterNorm`, has the following hypotheses. \(E/F\)
is an extension of number fields in a common universe, the adele quotient
of \(E\) is compact, and \(E\) is a cyclic \(F\)-algebra of degree \(l\)
for the automorphism \(\sigma\) (`IsCyclicAlgebra σ l`). `T` is a cuspidal
operator realization of \(\mathrm{GL}_{r+1}\) over \(E\), of arbitrary
rank, whose central character is unitary (`HasUnitaryCentralCharacter T`)
and whose class is stable under \(\sigma\). The conclusion is a unitary
Hecke character \(\chi\) of \(F\) whose composition with the idele-class
norm is a central character of `T`.

Unitarity of the upper central character is essential. A norm pullback of
a unitary character is unitary, while a stable cuspidal realization need
not have unitary central character: for \(E=F=\mathbb{Q}\) and
\(\mathrm{GL}_1\), the idelic absolute value is stable under the identity
and takes the value \(2\) on the idele with real component \(2\) and
finite components \(1\).

Galois stability identifies the upper realization with its arithmetic
pullback. The original central character and its pullback are then two
central characters of the same realization. Uniqueness equates them.
The stable automorphisms form a subgroup containing the generator, so
the character is invariant under the full cyclic Galois group.
`HeckeCharacter.cyclicInvariantHeckeNormPullback`, applied to this
invariant unitary character, supplies the unitary character of the base.

This is a derived norm-compatibility input for the spectral comparison
with arbitrary unitary central characters. Arthur–Clozel, *Simple
Algebras, Base Change, and the Advanced Theory of the Trace Formula*
(1989), Chapter 1, §6.3, printed pp. 56–57, carry out the comparison
leading to (6.5) with trivial central characters. Chapter 1, §4, printed
p. 42, gives the prior setup in which a character of the norm image of the
centre is chosen and pulled back through the norm to the upper centre. The
proof here uses arithmetic transport and class-field cohomology of idele
classes instead of a choice.
