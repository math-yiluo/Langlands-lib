# Trace class of irreducible admissible Hilbert representations

For a minimal parabolic pair the zero Levi lies in `K`, so the maximal
compact of the zero Levi is the entire zero Levi. First consider the
intertwiners from a test representation of dimension `d` of this
compact group to the irreducible inducing representation `σ`. Composing
with a fixed nonzero linear functional on `σ.Space` gives an injection
into the dual of the test space. Indeed, a nonzero intertwiner has
finite-dimensional closed invariant range, which is all of `σ.Space`
by irreducibility. The dual has dimension `d`, giving the multiplicity
bound with constant `1` for `σ`. The compact Frobenius reciprocity
bound `ParabolicPair.hasKTypeMultiplicityBound_normalizedInduction`
transfers that same constant to the principal series at every exponent.

This estimate is the one in Vogan, *Representations of Real Reductive
Lie Groups* (1981), Lemma 4.1.5, printed pp. 139–140. Knapp,
*Representation Theory of Semisimple Groups* (1986), Proposition 8.4
and its first remark, printed pp. 207–208, give the compact induction
argument and the multiplicity estimate.

For the Hilbert representation `π`, `subquotientTheorem` gives a
surjective intertwiner `q`
from a stable subspace of the induced Harish-Chandra module to the
Harish-Chandra module of `π`. Intertwiners of the compact type in the
Hilbert representation `π` take values in finite-dimensional stable
subspaces and hence in the compact-finite part. Admissibility makes
these vectors smooth. The compact action on the domain of `q` is
locally finite and weakly continuous, by restriction of the action
on the induced Harish-Chandra module. Thus
`CompactMaschke.exists_lift_intertwiner` lifts each such intertwiner
through `q`. Inclusion into the Hilbert principal series is
injective on the intertwiners into the domain of `q`. These two maps
give the dimension inequality that descends the bound to `π`.

Finally `globalCharacter` applies with multiplicity constant `1`.
It yields the ordinary global character for each Haar measure and
the trace of each slice operator for the specified split character.
The use of the multiplicity estimate to obtain the ordinary global
character follows the remark after Knapp's Theorem 10.2, printed p. 334.
