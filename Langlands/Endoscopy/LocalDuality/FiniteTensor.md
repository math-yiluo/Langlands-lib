# The normalized tensor description of first cohomology

`FiniteTensorStatement` states an implication from the two propositions
`Langlands.Tate.FreeTensorCupStatement` and
`Langlands.Tate.NormZeroCocycleStatement`. Let \(G\) be finite, \(A\)
an integral \(G\)-module and \(D\) a \(G\)-lattice of finite rank.
Suppose \(\alpha\in H^2(G,A)\) satisfies `IsTateClass`. Thus, for
every subgroup \(S\), \(H^1(S,A)=0\) and the restriction of \(\alpha\)
generates \(H^2(S,A)\) with order \(|S|\). The conclusion is finiteness
of \(H^1(G,A\otimes D)\) and existence of a unique isomorphism
\[
  e\colon (D_G)_{\mathrm{tors}}\longrightarrow H^1(G,A\otimes D)
\]
with the following representative formula. For each torsion coinvariant
\(\xi\), each lift \(x\in D\) and every two-cocycle \(a\) representing
\(\alpha\), one has \(\sum_g gx=0\) and \(e(\xi)\) is represented by
\[
   z(g)=\sum_t a(g,t)\otimes gt x .
\]
This is `IsTensorClassMap` applied to all \(a\) in the given class.
Tensor products use the lifted integers and the diagonal action.
`integralAction` regards the same action on \(D\) as a representation
over the integers for the definition of `TorsionCoinvariants`.

The mathematical origin is Tate–Nakayama in degree \(-1\) (Serre,
*Local Fields*, Chapter IX, §8, Theorem 14) together with the evaluation
order of Kottwitz (1984), §3.1.2.2. The norm on coinvariants has torsion-free
target and its composite with projection back to coinvariants is
multiplication by \(|G|\). Its kernel is therefore exactly the torsion.
The first premise supplies equality of the sizes of this finite kernel and
the cohomology group. To see why the formula singles out an isomorphism,
pair with the integral cocycle \(b(g)=gL-L\) from a complex logarithm
of an invariant character of \(D\), using the exponential \(w\mapsto
\exp(2\pi i w)\). The second premise gives cup class
\(|G|L(x)\alpha\). Since \(\alpha\) has order \(|G|\), its coefficient
modulo \(|G|\) determines the character value on \(\xi\). Characters
of \(D_G\) separate torsion elements. Hence equal output classes force
equal input classes, even for different lifts and representatives.
Equality of finite cardinalities then makes the relation a bijection,
and the cochain formula is additive in \(x\). The module states this
implication without asserting either premise.
