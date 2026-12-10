# Degrees of finite étale prime Tate quotients

`finrank_eq_natCard_geometricKernel_of_etale` computes the native rank of a finite étale isogeny over a field. The rank is constant on the connected target. At its geometric unit, the finite étale rank formula counts lifts of the unit to the source, which are exactly the geometric kernel points.

`finrank_nsmul_id_of_isUnit` applies this formula to multiplication by a positive integer \(N\) invertible in the base field. The geometric kernel is the \(N\)-torsion group of the abelian variety. In relative dimension \(g\) it has \(N^{2g}\) points.

For `TatePrimeQuotient.geometricKernelEquiv`, let \(q\) be the quotient and \(r\) its reverse map at level \(\ell^n\). The identity \(r\circ q=[\ell^n]\) puts every geometric point of \(\ker q\) in the \(\ell^n\)-torsion level. On that level, the defining property of the quotient identifies its kernel with the prescribed subgroup \(M\). Consequently `TatePrimeQuotient.finrank_q` gives \(\deg(q)=|M|\). When \(|M|=(\ell^n)^g\) and \(\ell\) is invertible, `TatePrimeQuotient.finrank_reverse_of_card` applies the rank formula for composition and cancels the positive factor \((\ell^n)^g\) to give \(\deg(r)=(\ell^n)^g\).

Tate uses these degree computations for the finite quotients in *Endomorphisms of Abelian Varieties over Finite Fields*, Invent. Math. 2 (1966), §2, Proposition 1, pp. 136–137.

## Axiom check

```text
'Langlands.AbelianVariety.finrank_eq_natCard_geometricKernel_of_etale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.finrank_nsmul_id_of_isUnit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.TatePrimeQuotient.geometricKernelEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.TatePrimeQuotient.finrank_q' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.TatePrimeQuotient.finrank_reverse_of_card' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
