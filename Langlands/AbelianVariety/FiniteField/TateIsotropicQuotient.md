# Polarizations from isotropic torsion

Let \(A\) be an abelian scheme over a field \(k\), let \(N=\ell^n\) for a prime \(\ell\) invertible in \(k\), and let \(q\colon A\to B\) be a `TatePrimeQuotient` with geometric kernel \(M\subseteq A[N](\bar k)\). Its reverse map \(r\colon B\to A\) is a finite étale isogeny. It satisfies \(r\circ q=[N]_A\) and \(q\circ r=[N]_B\).

For a homomorphism \(\lambda\colon A\to A^\vee\), `tateFiniteWeilForm` pairs a geometric \(N\)-torsion point \(x\) of \(A\) with the image of another point \(y\) under \(\lambda\), using the finite Weil pairing of \(A\) with its dual. If this form vanishes on \(M\times M\), `TatePrimeQuotient.exists_nsmul_eq_pullback` gives a homomorphism \(\mu\colon B\to B^\vee\) with
\[
N\mu=r^\vee\circ\lambda\circ r.
\]
Indeed, \(r\) sends \(B[N](\bar k)\) into \(M\). Functoriality and perfectness of the finite Weil pairing therefore show that the pulled-back homomorphism vanishes on geometric \(N\)-torsion. Since the multiplication kernel is finite étale, this vanishing holds on the kernel scheme. Factoring through \([N]_B\) gives \(\mu\).

`lineBundleMumford_homPullback` identifies \(r^\vee\circ\lambda_L\circ r\) with \(\lambda_{r^*L}\) by comparing the rigidified Poincaré and Mumford families. When \(L\) is ample, \(r^*L\) is ample by finiteness of \(r\). Over a field, ampleness persists under pullback to every geometric point of the base. The positive-division criterion for polarizations gives `TatePrimeQuotient.exists_polarization_of_isotropic`, which asserts that \(\mu\) is a polarization when \(\lambda=\lambda_L\). The same criterion with multiplier one gives `lineBundleMumford_isPolarization_overField`.

These are the finite-level divisibility and positivity steps used in Tate, *Endomorphisms of Abelian Varieties over Finite Fields*, Invent. Math. 2 (1966), §2, Proposition 1, pp. 136–137. The construction uses the finite Weil pairing and represents the division by factorization through multiplication on the quotient.

## Axiom check

```text
'Langlands.AbelianScheme.PolarizedFiniteLevel.lineBundleMumford_homPullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.PolarizedFiniteLevel.geometricallyAmpleBundle_of_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.PolarizedFiniteLevel.lineBundleMumford_isPolarization_overField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.TatePrimeQuotient.exists_nsmul_eq_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.TatePrimeQuotient.reverse_isogeny_etale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.TatePrimeQuotient.exists_polarization_of_isotropic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
