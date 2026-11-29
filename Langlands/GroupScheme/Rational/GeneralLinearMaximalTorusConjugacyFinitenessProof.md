# Finiteness of rational conjugacy classes of maximal tori in the general linear group

`Langlands.GroupScheme.generalLinearMaximalTorusConjugacyFiniteness` proves
`Langlands.GroupScheme.GeneralLinearMaximalTorusConjugacyFinitenessStatement`.
[Statement](GeneralLinearMaximalTorusConjugacyFinitenessStatement.md)
For every characteristic-zero nonarchimedean local field \(F\) and every
\(n\), there is a finite family of embedded maximal tori of
\(\mathrm{GL}_n\) over \(F\). Every embedded maximal torus is rationally
conjugate to one of them in the sense of `SubgroupConjugate`: there is a
rational point \(g\) and an isomorphism of the tori compatible with the
inner automorphism of \(g\).

## Assembly

The proof is in two steps.

1. `generalLinearMaximalTorusConjugacyFiniteness_of_finite_extensions`
   deduces the target statement from
   `Langlands.LocalField.FiniteSubextensionsBoundedDegreeStatement`. That
   statement says that \(F\) has finitely many subextensions of degree at
   most \(d\) in `AlgebraicClosure F`. The deduction applies it with
   \(d = n\). The private lemma
   `hasFiniteMaximalTorusConjugacyClasses_generalLinear_of_finite_extensions`
   carries out the argument for any infinite field \(F\) with finitely
   many subextensions of degree at most \(n\). Characteristic zero makes
   \(F\) infinite.
2. `generalLinearMaximalTorusConjugacyFiniteness` applies this reduction
   to `Langlands.LocalField.finiteSubextensionsBoundedDegree`, the proof
   of the bounded-degree statement in
   `Langlands/LocalField/FiniteSubextensionsBoundedDegreeProof.lean`.

## The reduction

Fix \(n\) and an infinite field \(F\) with finitely many subextensions of
degree at most \(n\).

*A regular point and its algebra.* Let \(T\) be an embedded maximal
torus. `Langlands.GroupScheme.generalLinearMaximalTorusRegularPoint`
gives a rational point of \(T\) whose image matrix \(X_T\) has a
separable characteristic polynomial. It also shows that the embedding of
\(T\) represents the scheme centralizer of that point
(`pointCentralizer`). Then
`Langlands.BaseChange.regularMatrixCentralizerAlgebra` shows that
\(F[t]/(\chi_{X_T})\), written `AdjoinRoot X_T.charpoly`, is an étale
\(F\)-algebra of dimension \(n\).

*Finitely many labels.* From the bounded-degree hypothesis,
`Langlands.LocalField.boundedEtaleAlgebraRepresentatives` gives finitely
many \(F\)-algebras. Every étale \(F\)-algebra of dimension at most \(n\)
is isomorphic to one of them. Each torus \(T\) gets a label: the index
of a model isomorphic to its algebra \(F[t]/(\chi_{X_T})\). The final
family picks one torus for each label that occurs. The family is
indexed by `Fin` of the cardinality of the set of labels that occur.

*Equal labels give conjugate tori.* Suppose two tori \(T\) and \(T'\)
have the same label. Then there is an \(F\)-algebra isomorphism
\(e : F[t]/(\chi_{X_T}) \cong F[t]/(\chi_{X_{T'}})\).
`Langlands.BaseChange.regularCentralizerAlgebraConjugacy` gives
\(q \in \mathrm{GL}_n(F)\) such that conjugation by \(q\) carries the
evaluation of each \(a\) at \(X_T\) to the evaluation of \(e(a)\) at
\(X_{T'}\).

Over the global sections \(A\) of any test scheme, a matrix that
commutes with the image of \(X\) also commutes with the image of every
polynomial evaluation of \(X\) (`commute_mapped_evaluation`). Apply this
to \(e\) and to \(e^{-1}\), evaluated at the roots of the two
characteristic polynomials. Then \(c\) commutes with the image of
\(X_{T'}\) exactly when \(q^{-1} c q\) commutes with the image of
\(X_T\) (`commute_conjugated_iff`). The identification of constant
points with mapped matrices (`pointsEquiv_constantPoint_rational`)
carries this to points of the group scheme. So the embedding of \(T\)
followed by the inner automorphism of \(q\) also represents the
centralizer of the point of \(T'\). Two monomorphisms that represent the
same subgroup functor are related by an isomorphism of their sources
that is compatible with the two maps (`isoOfIsRepresentedBy`). This
gives `SubgroupConjugate` between the two embeddings
(`subgroupConjugate_of_regularCentralizer`).

So every embedded maximal torus is conjugate to the chosen torus with
its label, which proves `HasFiniteMaximalTorusConjugacyClasses` for
`GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)`.

## Source

This is the case \(G = \mathrm{GL}_n\) of the finiteness assertion of
David Renard, *Représentations des groupes réductifs \(p\)-adiques*,
French edition dated 9 July 2026, § V.2.1, printed p. 104 (PDF p. 110).
For a characteristic-zero nonarchimedean local field, the set of
conjugacy classes under \(G(F)\) of maximal \(F\)-tori is finite. The
registered source is `renard-2026-representations-groupes-reductifs-padiques`.
That section recalls the assertion and refers to its reference [42] for
the proofs. The Lean proof uses the description of maximal tori of
\(\mathrm{GL}_n\) by étale algebras of dimension \(n\) sketched above.
