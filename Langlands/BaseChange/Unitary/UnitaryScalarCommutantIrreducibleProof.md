# Irreducibility with scalar commuting algebra

`unitaryScalarCommutantIrreducible` proves `UnitaryScalarCommutantIrreducible` for
the rational Borel model and the normalized smooth principal series of the
published statement.

The model identifies the ambient group with the rational points of a connected
reductive group and identifies its Borel and radical with their rational-point
images. The represented-parabolic quotient theorem gives compactness of the
Borel coset space via the homeomorphism on quotients. The rational-point
homeomorphism also supplies second countability and a compact open subgroup
basis at the identity. The torus is commutative and each compact subset of
the unipotent radical is contained in a compact subgroup, so both factors
are unimodular. The modular character of the Borel is therefore the action
modulus on its radical. The ambient group is unimodular by
`rationalReductiveUnimodularity`.

The isomorphism `ClosedSemidirect.Character.normalizedInductionIso` identifies
the principal series with normalized parabolic induction on the same closed
subgroups. The one-dimensional inducing representation is admissible and its
usual complex Hermitian form is invariant because the character has norm one.
Compact-quotient induction gives admissibility and an invariant positive form.
Evaluation at the identity is surjective, which makes the principal series
nonzero. Compact open subgroup cofinality and `admissibleUnitarySemisimplicity`
then give an invariant complement to every subrepresentation. If a proper
nonzero subrepresentation existed, projection along its invariant complement
would be a nonscalar equivariant endomorphism, by
`exists_nonscalar_endomorphism_of_semisimple`.

Casselman, *Introduction to the theory of admissible representations of
p-adic reductive groups*, draft of 1 May 1995, proves admissibility under
compact-quotient induction in Theorem 2.4.1, applied to parabolic induction
just before Proposition 3.1.1 on printed p. 32. Proposition 3.1.4 on printed
p. 33 gives unitarity, and Proposition 2.1.14 on printed pp. 22–23 gives
semisimplicity. Source ID `casselman-1995-admissible-representations`,
SHA-256 `78b921fc6331ad2b75389f37d15bd5ac3399e6cfc2d7555e1a4d666e0d42612a`.

Keys, *Reducibility of unramified unitary principal series and class-1
representations*, Math. Ann. 260 (1982), §2, printed p. 399, computes the
commuting algebra to which the irreducibility criterion applies.
Source ID `keys-1982-reducibility-unramified-unitary-principal-series`,
SHA-256 `f0d598d7b84295069c7c360c4fcf6142deacb0b53a6f8e8988f54356827fbb26`.
