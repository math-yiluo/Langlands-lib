# Basic properties of normalized parabolic induction

Let \(G\) be a linear real reductive group of inner type, with maximal compact subgroup \(K\),
and let \(P = MAN\) be a parabolic pair. `InductionBasicStatement` collects three properties of
normalized induction \(\operatorname{Ind}_P(\sigma \otimes e^{\nu} \otimes 1)\) (Knapp,
*Representation Theory of Semisimple Groups*, 1986, §VII.2, printed pp. 169–171, and
Proposition 8.4, printed p. 207):

1. it is unitary when \(\sigma\) is unitary and \(\nu\) is imaginary;
2. induction in stages holds for every parabolic pair \(Q\) of the zero Levi \(M\)
   (`HasParabolicInductionInStages P Q`);
3. for irreducible unitary \(\sigma\) there is one constant \(C\) such that, at every complex
   exponent \(\nu\), the induced representation is admissible and every irreducible \(K\)-type
   \(\tau\) occurs with multiplicity at most \(C \dim \tau\).

## Main results

- `inductionBasicStatement_of_irreducibleUnitaryMultiplicity` proves `InductionBasicStatement`
  from `IrreducibleUnitaryMultiplicityStatement`: every irreducible unitary Hilbert
  representation of a linear real reductive group is admissible and satisfies a linear
  `K`-type multiplicity bound (Knapp 1986, Theorem 8.1; Wallach, *Real Reductive Groups I*,
  1988, Theorem 3.4.10).
- `inductionBasicStatement : InductionBasicStatement` applies it to
  `irreducibleUnitaryMultiplicity`, the Library's proof of
  `IrreducibleUnitaryMultiplicityStatement` (module `IrreducibleUnitaryMultiplicityProof`).

## Proof

The three clauses come from three theorems.

1. `inductionUnitaryStatement` (unitarity for inner-type groups).
2. `inductionInStagesStatement` (induction in stages for every linear real reductive group, with
   no inner-type hypothesis).
3. `inductionTypeBound_of_irreducibleUnitaryMultiplicity`: the hypothesis, applied to the zero
   Levi \(M\) (itself a linear real reductive group, `P.zeroLevi`) and the irreducible unitary
   representation \(\sigma\), gives admissibility of \(\sigma\) for \(K \cap M\) and a constant
   \(C\) with multiplicities at most \(C \dim\); Frobenius reciprocity for the compact picture
   carries both to \(\operatorname{Ind}_P(\sigma \otimes e^{\nu} \otimes 1)\) with the same
   \(C\), at every \(\nu\).
