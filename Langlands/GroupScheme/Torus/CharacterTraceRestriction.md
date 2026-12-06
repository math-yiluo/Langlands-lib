# Restricting a descended character orbit sum

`characterLattice.exists_orbitSum_restrict` concerns a morphism \(s\colon S\to T\)
over \(k\) with \(S\) split, and a Galois extension \(E/k\) with finite
automorphism group. If an \(E\)-character \(\chi\) of \(T_E\) restricts to
the base change of \(a\in X^*(S)\), there is a \(k\)-character \(c\) of
\(T\) whose base change is the sum of the conjugates of \(\chi\).
The restriction of \(c\) is \(|\operatorname{Aut}_k(E)|a\).

The sum descends by `galoisInvariantLattices`. By naturality of the character
action, each summand restricts to the base change of \(a\), so the restriction
of the sum is the base change of \(|\operatorname{Aut}_k(E)|a\).
Injectivity of base change for the character lattice of the split torus \(S\)
gives the claimed equality over \(k\).
