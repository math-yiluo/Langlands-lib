# Generator independence for essentially square-integrable local lifts

Arthur–Clozel, *Simple Algebras, Base Change, and the Advanced Theory of the
Trace Formula* (1989), Chapter I, §6.3, printed p. 57, proves generator
independence by using global lifts of a common lower representation.
Henniart–Lemaire, *Changement de base et induction automorphe pour GL_n en
caractéristique non nulle* (2011), II.6.18, printed pp. 132–133, uses partial
Rankin–Selberg poles to compare the two global lifts.

`Langlands.BaseChange.sigmaLiftGeneratorIndependence_of_globalization_and_uniqueness`
proves `SigmaLiftGeneratorIndependenceReductionStatement`. The conclusion is
`SigmaLiftGeneratorIndependenceStatement` for all ranks and degrees, with
five premises.

| Premise | Input used in the proof |
| --- | --- |
| `CyclicGlobalizationWithSplitPlacesTCStatement` | Realizes the local extension at a unique place over a totally complex number field, with two split finite places and all infinite places split. See Arthur–Clozel I, proof of Proposition 6.9(ii), printed p. 69, and Henniart (2000), §3.3, printed p. 449. |
| `GeneralLinearDiscreteSeriesGlobalizationStatement` | Globalizes the normalized lower action up to an unramified determinant twist and supplies supercuspidal components at the two split finite places. See Arthur–Clozel I, Lemma 6.5, printed pp. 54–55, and Henniart–Lemaire II.6.7–II.6.9. |
| `CuspidalCyclicBaseChangeLiftAnyDegreeStatement` | Gives the two cuspidal lifts with arithmetic weak base change at almost every place and distributional lift identities at the distinguished place. See Arthur–Clozel I, Proposition 6.9, and Henniart–Lemaire II.6.18–II.6.20, printed pp. 132–135. |
| `CuspidalEulerConstituentRecoveryTCStatement` | Identifies two cuspidal classes whose cofinite Euler polynomials agree. The totally complex form uses the pair-factor argument of Jacquet–Shalika (1981), §4.1 and Theorem 4.2. |
| `SigmaLiftUniquenessStatement` | Identifies the two irreducible lifts for the first local generator. See Arthur–Clozel I, Theorem 6.2(a) and Lemma 6.3, printed pp. 51–52, and Henniart–Lemaire II.2.9, Remarque (2), printed p. 70. |

## Rank at least two

The field globalization identifies the first local generator with a global
generator. The second is represented by a power coprime to the extension
degree. Reindexing a split cyclic chart by the corresponding unit modulo the
degree preserves the splitting conditions for this power.

A real determinant power makes the lower action square-integrable. Its
transport to the lower completion admits a cuspidal globalization up to a
unitary unramified twist. Pulling this twist back to the original field and
multiplying it by the normalizing power gives one continuous character of
the lower multiplicative group.

The proof applies the cuspidal lift premise for both generators to the same
unitary lower presentation. Arithmetic weak base change makes their upper
Euler polynomials equal outside a finite set. The upper field is totally
complex because the lower field is totally complex. Euler constituent
recovery for singleton families identifies the upper cuspidal classes. The
comparison of their spectral presentations identifies the local components
at the unique upper place. The two tensor lift identities transport to the
actual completions and then to that common upper action.

Twisting the given lift by the combined lower character and its norm
pullback gives a lift of the same normalized lower action. Fixed-generator
uniqueness identifies that twisted upper action with the common upper
component. The lift identity for the second generator transports along
this equivalence. Twisting by the inverse character cancels both twists and
gives the claimed lift of the original representations.

## Ranks zero and one

In rank zero the upper general linear group is trivial. The two entrywise
automorphisms and the two norm functions agree, so the same linear map and
constant give the second lift identity. In rank one,
`rankOneSigmaLift_changeGenerator` compares the two concordance relations
using Hilbert 90 and integration over the common compact centralizer
quotient. The spectral valuation on the finite upper extension realizes
its supplied module topology and provides the local-field structure used
in the rank-one and higher-rank arguments.
