# Finite-field models with the geometric Springer orbits

`SpringerLatticeDescentStatement` concerns the reduced affine Springer
fibre \(R\) at a generically regular parameter over an algebraic closure
\(K\) of a finite field \(k\). It uses the split comparison in good
characteristic, an ind-projective presentation of the fibre, a finite-type
stage presentation of the local Picard functor, and a lift \(l\) of the
component group modulo torsion by a finitely generated torsion-free
commutative group \(\Lambda\).

Suppose a scheme \(U\) over \(k\) is the reduction of an ind-projective
presentation and an isomorphism \(e:U_K\simeq R\) is given. A commutative
group scheme \(J\) locally of finite type acts on \(U\) with quasi-compact
geometric stabilizers. Let \(D\) be a `Counting.DiscreteSubgroup` of \(J\).
The comparison asks for the following equivalence on \(K\)-points of \(U\).
Two points differ by the action of some \(d\in D(K)\) if and only if their
images in the Springer functor under \(e\) differ by the Picard action of
some \(l(i)\), \(i\in\Lambda\). The map `z` uses the pullback adjunction
to express those images as affine tests over \(K\).

Then \(U/D\) as an fppf sheaf is a reduced proper \(k\)-scheme admitting
affine neighborhoods of finite sets. The quotient map is étale and
surjective and restricts to a finite surjection on a reduced projective
closed subscheme of \(U\).

This is a derived application of the geometric truncation argument of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §3.4, Proposition
3.4.1 (p. 43), to the finite-field orbit quotient in §8.1. The comparison
on points is designed to identify the kernel pair of the geometric
quotient in `SpringerSchemeQuotientStatement` and hence allow the use
of `LatticeSchemeDescentStatement`. The model, isomorphism, stabilizer
condition and orbit comparison are hypotheses. Projectivity of the
quotient itself is outside the conclusion.
