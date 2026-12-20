# The paired operator in the connected comparison

`ClassicalRemovalStatement` combines two implications for the tempered
case of AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, §D.2, pp. 181–182, and §D.4,
pp. 188–189. It uses the normalization of §1.8, Theorem 1.8.1(1), and
the comparison of the Levi identity on p. 30 with the method of Lemma
6.3.1, pp. 106–107. The hypotheses include the transfer, geometric and
analytic inputs to those implications.

## Fixed inducing classes

Let \(L\) be a finite family of irreducible admissible representations
of the Levi of \(P\), with \(W\) the conjugation induced by a lift \(w\).
Take **all** indices \(a\) for which \(\pi_a\circ W^{-1}\simeq\pi_a\).
Use the proper Levi, measure-preserving product coordinates, finite order
action, signed cycles, pairwise inequivalent external products and
Whittaker axes of `ClassicalGenericActionStatement`. Its smaller-degree
ECR2 and tensor assumptions, residual slot, GL cycle matches and weighted
Levi identity are imposed on these data. The maps \(A_a\) in that identity
go from \(\pi_a\circ W^{-1}\) to \(\pi_a\).

Use the closed parabolic and integration domain, open cell and open
character kernel required in that comparison. For each **Levi** generic
fixed member assume the two Jacquet values for a common nonzero Levi
functional, the first value nonzero, and the Whittaker equation for the
operator \(R_a\). Assume the closedness, compactness, localization and
Bruhat hypotheses of `ConnectedRemovalStatement`, smooth inflation of
the members of \(L\), and multiplicity one wherever a Levi functional
exists. Heredity and transport by \(A_a\) then supply the induced
multiplicity conditions. The self-map used below is
\[
 T_a=P.\mathrm{map}(A_a)\circ R_a.
\]
No equation on the generic summands is required as a hypothesis.

## Passing to the connected distribution

`CharacterFamily.select` pulls a family back by a function `pick` from
another finite index set. On this selected Levi family require
`SmoothStrong` for the given pairing and fixedness of every generic
member. Its fixed classes map to the original fixed classes by `ix`.
Restrict the stated finite irreducible splittings and the operators
along this map, retaining every summand. Assume admissibility of these
inductions. The distribution on \(G\) is
\[
 F(f)=\sum_b\operatorname{tr}\bigl(I_P(\pi_{\mathrm{ix}(b)})(f\,dg)
                         T_{\mathrm{ix}(b)}\bigr).
\]
The sum is over the selected fixed classes. The coefficient of each
term here is one. The grouped weights in the **Levi** identity enter
the determination of \(A_a\) and need not equal one.

The identity selection gives the usual connected case. In the even
orthogonal application of Remark D.2.2 the lift and the tests belong
to the connected group. The selection permits a choice of connected
representatives after restriction and averaging. The proportionality
and regular-test hypotheses below must hold for the selected
distributions. Identifying these distributions with the index-normalized
ones of the remark requires a separate restriction calculation.

On the second group use the finite admissible irreducible family
\(\sigma'\), Haar measure \(dh\), and weights given by the common
identity values of the pairings. Assume `SmoothStrong` for each
specified datum there and `RegularTest` for these families, measures
and matching relation. If the weighted character on the second group
equals \(zF\) on matching tests, then \(z=1\), the two distributions
agree there, and some nonzero test on \(G\) has \(F(f)=1\).
