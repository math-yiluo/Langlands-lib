# Characters and determinant twisting on the full local spectrum

`Langlands.Endoscopy.Tempered.residualSpectrum` proves
[`ResidualSpectrumStatement`](ResidualSpectrumStatement.md) in all seven
universes. Fix a key of the packet table, let \(G\) be its local group
with regular Haar measure, and let \(H\) be its open identity subgroup.
Write \(c(g)\) for the component index, zero on \(H\) and one elsewhere.

## Independence and restriction of tests

For a finite subset of `LocalGroup.Irr`, enumerate its elements by
`Fin n`. The chosen model of each class is irreducible by
`SmoothRep.IrreducibleIsoClass.exists_eq` and admissible by the subtype
condition. An equivalence between two models would identify their
isomorphism classes, hence their indices in this enumeration. Thus
`Character.finiteFamilyLinearIndependence` applies. Transporting along
the enumeration proves independence on every finite subset and hence
on the full index type. The injective linear map `LinearMap.ltoFun`
then gives independence of the underlying functions on the entire
Schwartz–Bruhat space, as required by `PacketTable.Independent`.

An open subgroup is closed, so \(c\) is locally constant. Restricting
\(f\) to \(c=d\) and extending by zero takes a locally constant function
of the pair \((c(g),f(g))\) and can only shrink the support. This gives
a Schwartz–Bruhat test for each \(d\). A pointwise sum is a sum in this
test space, so additivity of each distribution proves the second part
of `ComponentTests`.

## The permutation and its trace

Suppose \(\chi\) has the specified signs. Its kernel contains \(H\) and
is therefore open. The twist of each chosen model is admissible by
`isAdmissible_twist_iff` and irreducible by `isIrreducible_twist_iff`.
Take its isomorphism class. The chosen model of that class is equivalent
to the actual twist by `irreducibleIsoClass_eq_iff_nonempty_equiv`.
Transporting admissibility back along this equivalence gives a class
\(t(a)\) in `LocalGroup.Irr` and retains the required equivalence.

Since \(\chi(g)=\mathrm{parityCharacter}(c(g))\), the weight is locally
constant. Applying `Character.distribution_eq_of_equiv` and then
`Character.distribution_twist_weightedTest` gives, for every full test,
\[
  \Theta_{t(a)}(f)=\Theta_a(\chi f).
\]
Applying this twice gives \(\Theta_{t(t(a))}=\Theta_a\) because
\(\chi^2=1\) pointwise. Independence makes the character map injective,
so \(t(t(a))=a\) and \(t\) is its own inverse. Finally, on a test
supported on component \(d\), the weighted test is precisely
\(\mathrm{parityCharacter}(d)\,f\). Linearity yields the trace rule
of `DetTwist`.

The component convention comes from AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
(ECR2) and Remark 1.6.2(1)–(3), pp. 22–23, with the Levi identity on
p. 30 as motivation. The proof concerns all admissible irreducible
classes. Stability of a particular packet and its pairing law are
separate questions.
