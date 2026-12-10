# Faithfulness of the away Tate action

`rationalAwayHomPMap` sends a prime-local homomorphism to its rational
away Tate action. `rationalAwayHomPMap_injective` detects equality of prime-local
abelian-scheme homomorphisms at one algebraically closed point of a
connected locally Noetherian base. The base must invert a prime \(q\)
coprime to \(p\).

Clear a denominator prime to \(p\). If the resulting actual map acts
trivially on the rational away Tate module, injectivity of integral
Tate rationalization and surjectivity of evaluation show that it kills
the \(q^k\)-torsion for every \(k\) at the chosen point. Finite étale
torsion detection extends this vanishing to each torsion kernel. At
every geometric point the \(q\)-power torsion is dense, so the actual
map is zero on each geometric fibre. Factorization through the base
for abelian schemes with a section then gives zero globally.
