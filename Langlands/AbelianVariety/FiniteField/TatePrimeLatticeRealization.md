# Quotients realizing sublattices of a prime Tate module

Let \(A\) be a polarized abelian scheme over a field \(k\) and let \(\ell\) be a prime invertible in \(k\). Write \(T=T_\ell A\) for the integral Tate module formed using the geometric point over the algebraic closure of \(k\).

`TatePrimeQuotient A ℓ n M` records a finite étale subgroup scheme of \(A[\ell^n]\) and its quotient \(q\colon A\to B\). The geometric level map of \(q\) has kernel \(M\). Multiplication by \(\ell^n\) factors through \(q\) via `reverse`, the map \(r\colon B\to A\). Both composites of \(q\) and \(r\) are the respective multiplications by \(\ell^n\).

`nonempty_tatePrimeQuotient` constructs this quotient from a Galois-stable \(\mathbb Z_\ell\)-submodule \(M\) of the geometric \(\ell^n\)-torsion. The comparison `exists_galois_eq_fiberMonodromy` matches the action of each pointed fundamental group element on any one point of a finite étale fibre by the action of a field automorphism. It descends the point to a finite separable intermediate field, extends the embedding obtained by evaluating monodromy on that field's spectrum to the algebraic closure, and uses naturality to return to the original point. The kernel-point equivalence then transfers the given stability to the pointed action, so invariant subgroup realization and the polarized quotient construction apply.

`TatePrimeQuotient.mem_range_reverse_iff` identifies \(r(T_\ell B)\) with the inverse image of \(M\) under level reduction. The proof lifts through the prime-and-away decomposition of the full Tate module, applies the full-module image criterion for a reverse quotient, and restricts back to the prime component. Level reduction is surjective by divisibility over the algebraic closure, and `ker_tatePrimeEvaluation` identifies its kernel with \(\ell^n T\). For a stable submodule \(L\subseteq T\), the reduction of \(L\) is stable by equivariance. Taking \(M\) to be this reduction gives \(r(T_\ell B)=L+\ell^n T\) in `TatePrimeQuotient.range_reverse_eq_sup`.

In Proposition 1 of Tate, *Endomorphisms of Abelian Varieties over Finite Fields*, Invent. Math. 2 (1966), §2, pp. 136–137, the choice \(L=W\cap T\) gives the sublattices used in the proof. The results here construct their realizing quotients over the ground field using torsion subgroup schemes.

## Axiom check

```text
'Langlands.AbelianVariety.exists_galois_eq_fiberMonodromy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianScheme.FiniteEtaleSubgroup.QuotientData.exists_primeMap_inverseMultiple_iff_levelMap_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.TatePrimeQuotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.TatePrimeQuotient.reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.TatePrimeQuotient.q_reverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.TatePrimeQuotient.reverse_q' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.TatePrimeQuotient.mem_range_reverse_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.surjective_tatePrimeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.ker_tatePrimeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.nonempty_tatePrimeQuotient' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.nonempty_tatePrimeQuotient_of_stable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.TatePrimeQuotient.range_reverse_eq_sup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
