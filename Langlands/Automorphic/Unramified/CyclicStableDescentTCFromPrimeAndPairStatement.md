# Totally complex cyclic stable descent from prime descent and pair multiplicity

`Langlands.Automorphic.Unramified.CyclicStableDescentTCFromPrimeAndPairStatement`
has conclusion `CyclicStableDescentTCStatement`. For a totally complex
base \(F\) and a cyclic extension \(E/F\), a unitary cuspidal class over
\(E\) stable under the supplied Galois generator has a cuspidal weak
descent of the same rank over \(F\). All cuspidal classes weakly lifting
to the upper class are the finite-order determinant twists of this descent
by the powers \(\eta^i\), \(0 \leq i < [E:F]\), of the supplied
norm-kernel character \(\eta\). Those powers give distinct classes. Weak
lifting is the cofinite residue-degree identity of Arthur–Clozel
III.1.1 and (1.1), printed p. 199 (PDF p. 213).

The proposition quantifies three inputs.

| Input | Use in the descent |
| --- | --- |
| `CyclicPrimeStableCuspidalDescentTCStatement` | Descend a stable unitary cusp across a prime-degree cyclic step. This is the existence clause of Arthur–Clozel III.4.2(d), printed p. 202 (PDF p. 216), with a unitary lower realization. |
| `CyclicPrimeTwistedCuspidalObstructionTCStatement` | Exclude the twist relating the intermediate cusp to its Galois conjugate if its restricting character has the exact norm kernel for the bottom prime step. This is the prime-degree finite-order form of Clozel–Rajan, Theorem 1 (PDF p. 2), with conjugation by inverse pullback. |
| `CyclicWeakBaseChangePairMultiplicityTCStatement` | Apply the constituent-pair equality to two copies of a unitary cuspidal weak lift. The count on the upper side is one. On the lower side the identity twist already contributes one, so no other norm-kernel power in range can fix the cusp. This is the self-pair use of the pole-order comparison in Arthur–Clozel III.6.3, printed p. 217 (PDF p. 231). |

With the fields in `uF`, `uE` and the spectral presentations in `uV`, `uW`,
the first and third premises are supplied at `.{uF, uE, uV, uW}` and
`.{uE, uE, uW, uW}`. The obstruction is supplied at `.{uF, uE}` and
`.{uE, uE}`. The intermediate field belongs to `uE` and is totally
complex by `NumberField.isTotallyComplex_of_algebra`. The specialization
`.{0, 0, uV, uV}` gives the descent proposition used for Harris's
construction.

This is a derived form of `CyclicStableDescentTCReductionStatement`.
In the bottom-prime induction, fibre comparison is needed over the
intermediate field and over the original base. The theorem
`cyclicCuspidalFiberTC` supplies both applications of Arthur–Clozel III.3.1,
printed p. 201 (PDF p. 215), including the final comparison with an
arbitrary cuspidal class lifting weakly to the same upper cusp.
For a prime bottom step \(K/F\), `HeckeCharacter.cyclicPrimeNormCharacterRestriction`
shows that a character of \(K\) trivial on norms from \(E\) is Galois
invariant. If its order is \([K:F]\), its restriction to \(F\) has norm
kernel for \(K/F\). The theorem `isobaricWeakBaseChangeTower` composes
the weak lifts across the tower, and `isobaricWeakBaseChangeEquivariance`
transports a weak lift under compatible Galois conjugation.
`cuspidalDeterminantTwistArithmeticComap` transports the determinant-twist
relation under pullback. By `cuspidalWeakBaseChangeNormTwist`, twisting a
descent by a character trivial on norms preserves its weak lift.

In degree one, `cuspidalSpectralAttachmentExistence` supplies an attached
spectrum of the upper cusp in each required presentation universe.
`cuspidalSpectralArithmeticComap` transports the first attachment along
the field isomorphism to the lower cusp. In composite degree, proving
stability of the intermediate descent addresses the gap in Arthur–Clozel
III.6.3 identified by Clozel–Rajan at the end of §2 (PDF p. 7).

## Sources

- Arthur and Clozel, *Simple Algebras, Base Change, and the Advanced Theory
  of the Trace Formula*, Annals of Mathematics Studies 120 (1989).
  `arthur-clozel-1989-base-change`, SHA-256
  `c2e47ee562810367ebcacd3f1c242eda40b9e78b271668e36d99ce31001f9a19`.
- Clozel and Rajan, *Solvable base change*, arXiv:1806.02513v1 (2018).
  `clozel-rajan-2018-solvable-base-change`, SHA-256
  `d63e845fb86bb7dcdb01f72480374894161ebc289ab52eee1b7e97d84d1d2b4d`.
