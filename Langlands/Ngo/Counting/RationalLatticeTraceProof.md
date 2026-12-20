# Rational torsor masses and character traces in all positive degrees

`Langlands.Ngo.Counting.rationalLatticeTrace` proves
[`RationalLatticeTraceStatement`](RationalLatticeTrace.md), the rational
quotient formulation of Ngô, Proposition 8.1.13 and the formula following it.
The proof defines the sequence on the original geometric points. This makes
it possible to compare all compatible lattice quotients with the same
sequence, once a component lift has been fixed.

## Finiteness and the torsor class

Let \(P=G(\bar k)\), let \(c:P\to B\) be the component projection, and
write \(\sigma,\tau\) for geometric Frobenius on \(P,X(\bar k)\), respectively.
The initial component lattice \(L\) gives a finite type group quotient by
[`latticeGroupExistence`](LatticeGroupExistenceProof.md). Together with
the given finite type orbit quotient \(X\to Y\), this supplies
`HasFiniteTypeLatticeQuotients`. Apply
[`finiteQuotientComparison`](FiniteQuotientComparisonProof.md) to two copies
of this action. Only its first conclusion is needed, namely finiteness of
`DegreeTwists` for every \(n>0\).

In degree one `changeFrobenius` substitutes \(\sigma^1=\sigma\) and
\(\tau^1=\tau\). This gives finiteness of `SchemeTwists` and identifies
the two normalized masses for every invariant character. By
[`quotientTwists`](QuotientTwistsProof.md) there is an equivalence \(e\)
from rational quotient objects to `SchemeTwists`, so `IsFinite.of_equivalence`
gives finiteness of the rational groupoid. The same theorem supplies
smoothness of the Galois module, geometric sections \(s_A\) and an invariant
class \(\mathrm{cl}(A)\) in continuous \(H^1(k,P)\) represented by the
cocycle of any section. [`pointCharacter`](PointCharacterProof.md) gives
finiteness of this cohomology group and a finite-order component lift for
every character \(\kappa:H^1(k,P)\to K^\times\).

## Refinement for an arbitrary lift

Fix any such lift \(\chi:B\to K^\times\). Then \(\psi=\chi\circ c\) has
finite order by precomposition and is \(\sigma\)-invariant by `IsComponentLift`.
In `descend`, invariance gives \(\psi(p(\sigma p)^{-1})=1\), so \(\psi\)
factors through a character \(\xi\) of the coinvariants \(P_\sigma\).
Precomposition with \(P\to P_\sigma\) is injective by surjectivity of
this map. It therefore reflects finite order.

Apply the refinement clause of [`latticeChoice`](LatticeChoiceProof.md)
to the restriction of \(\xi\) to torsion, using \(\xi\) itself as the
extension. The resulting subgroup satisfies
\(L'(\bar k)=L(\bar k)\cap\ker\psi\) and has finite index in \(L(\bar k)\).
Both quotients are represented and of finite type. The map \(X/L'\to Y\)
is finite étale surjective, commutes with the two quotient maps and gives
separatedness of \(X/L'\) over \(k\) if \(Y\) is separated over \(k\).

## One sequence of masses

Set \(t(0)=0\), an arbitrary choice. For \(n>0\) take `degreeMass`, so
\[
 t(n)=\#(\ker c)^{\sigma^n}
 \sum_{[(x,p)]}\frac{\psi(p)}{\#\operatorname{Aut}(x,p)},
 \qquad p\cdot\tau^n(x)=x.
\]
In degree one the twist of \(e(A)\) is \(z_{s_A}(\sigma)\). The cocycle
identity in `IsComponentLift` gives
\[
 \psi(z_{s_A}(\sigma))=\kappa([z_{s_A}])=\kappa(\mathrm{cl}(A)).
\]
Thus `weight_ext` identifies `torsorWeight` with the pullback of
`twistWeight`. The lemma `weightedCard_pullback` preserves the sum with its
automorphism denominators, and
[`neutralPoint`](../../GroupScheme/FiniteFieldTorsorPoint/NeutralPointsProof.md)
identifies \(G^0(k)\) with \((\ker c)^\sigma\). Together with
`changeFrobenius` this yields the required value at one.

For each finite \(E/k\), the degree \(n=[E:k]\) is positive. The theorem
[`extensionMass`](ExtensionMassProof.md) at that degree identifies
`IsExtensionMass` for a scalar \(m\) with \(m=t(n)\), including the
normalization by \(\#G^0(E)\).

## Traces on any compatible quotient

The lemma `traces` takes any finite type presentation \(G\to Q,\ X\to Z\)
whose lattice is killed by \(\psi\). For separated \(Z\) it applies
[`degreeLattice`](DegreeLatticeProof.md) with actual compact supports.
For a supplied `CompactExtension` satisfying `AgreesOnSeparated` and
`HasLocalization` it applies [`finiteTypeLattice`](FiniteTypeLatticeProof.md)
without requiring separatedness. In each case the theorem gives the action
on \(Z\), the invariant component character of \(Q\) pulling back to
\(\psi\) under the coefficient identification, and one family of geometric
Frobenius operators on the character spaces. The alternating traces of their
\(n\)-th powers map to `degreeMass` for every \(n>0\). Proof irrelevance
identifies the finiteness witnesses in these formulas with the ones used
to define \(t\), giving `HasRationalLatticeTraces`.
