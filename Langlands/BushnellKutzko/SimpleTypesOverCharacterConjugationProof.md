# Transport of types over conjugate simple characters

`Langlands.BushnellKutzko.simpleTypesOverCharacterConjugation` proves
`SimpleTypesOverCharacterConjugationStatement` with independent
universes for the field, vector space and representation carrier.
Let \(F\) be a nonarchimedean local field, \(V\) a finite-dimensional
\(F\)-vector space of positive dimension, and \(\psi_F\) a fixed
additive character satisfying `IsBKAdditiveCharacter`. The two simple
strata \([\mathfrak A,n,0,\beta_i]\) have the same principal order
\(\mathfrak A\) and level \(n\), with
\(\theta_i\in C(\mathfrak A,0,\beta_i)\) for \(i=1,2\).
If the second subgroup–character pair is `CharacterPair.conj u` of the
first for \(u\in U(\mathfrak A)\), the theorem gives
`J₂ = u⁻¹ J₁ u` and transports every simple type over \(\theta_1\) to
a simple type over \(\theta_2\) by `j ↦ ρ(u j u⁻¹)`.

## The subgroup equality and the common character

`simpleJ_eq_conjugate_of_characterPair_eq` recovers the prescribed
equality by intersecting the character normalizer with the order
units. This characterization of \(J\) is used at the start of the
proof of BK94 (3.4), printed p. 124, via the normalizer formula in
BK93 (3.3.17), printed p. 112. Apply `isSimpleTypeDataOver_conj`
with `g = u⁻¹` to the source data. This gives a stratum with the same level
on the chain carried by `g`, and its character pair is the target
pair. Because `g` is an order unit, it preserves each lattice, so the
order of the conjugated chain is the common order.

## Transport on the common order

With equal character pairs, `simpleJ_eq_of_characterPair_eq` identifies
`J` and `J¹`, the latter by intersection with `U¹(𝔄)`. The Heisenberg
representation and beta-extension are pulled back along these
identifications. `extensions_of_characterPair_eq` checks their
properties, using the Heisenberg intertwining formula to compare the
two centralizer double cosets. This is the Heisenberg and beta-extension
step in the proof of BK94 (3.4), printed p. 124.

BK94 (3.5), printed p. 125, characterizes the finite factor by
triviality on \(J^1\), cuspidality and homogeneity. The Lean proof
pulls back `σ` along the equality of `J`, preserving smoothness and
triviality on `J¹`, and compares the finite reductions to transport
its homogeneous cuspidal form. `simpleCharacterInvariants` gives equal
ramification indices after placing both characters on the same
chain. The relative periods are equal. The common residue scalar
image on layer zero gives a residue field isomorphism `γ`. Powers of
an element of the character normalizer shifting the chain by one
extend that comparison to every layer. The cyclic reindexing from
the chain translation and semilinear layer maps then give bases
and reductions for the target relative order. The reduction of a
target relative order unit is the field image of a source reduction,
with the layers permuted, for any source unit in the same `J¹` coset.

Pull back the single cuspidal factor `σ₀` along the inverse field
isomorphism of general linear groups. Irreducibility follows from
the group isomorphism, and cuspidality follows from the Sylow
normalizer and largest normal `p`-subgroup descriptions in
`SimpleTypesFiniteParabolics`. The transported `σ` takes the same
value on the matched units because it is trivial on `J¹`.
`FiniteTensor.reindexEquiv` and the field pullback identity for tensor
powers identify its restriction with the tensor power of the new
cuspidal factor. Transport of the pair isomorphism with the tensor
of the beta-extension and `σ` completes the data on the common order.
The final subgroup cast expresses those data on the very domain
specified by the equality `J₂ = u⁻¹ J₁ u`.

## Sources

Bushnell–Kutzko, *Simple types in GL(N): computing conjugacy classes*
(1994), (3.4) and the start of its proof, printed p. 124 (volume PDF
p. 137), and the finite-factor criterion (3.5), printed p. 125 (volume
PDF p. 138).
Literature ID `bushnell-kutzko-1994-simple-types-conjugacy-classes`,
SHA-256 `fd2077476192d9db15188feea9ff73774fe96296a2a31412d612f2081581efaa`.

Bushnell–Kutzko, *The admissible dual of GL(N) via compact open
subgroups* (1993), (3.3.17), printed p. 112 (PDF p. 124), and (5.1.1),
printed p. 158 (PDF p. 170). The beta-extension definition (5.2.1) and
the comparison of extensions in the following remark are on printed p. 166
(PDF p. 178). The proof of (5.7.1) begins on printed p. 195, with the
finite-group argument on p. 196 (PDF pp. 207–208).
Literature ID `bushnell-kutzko-1993-admissible-dual-gln`, SHA-256
`811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
