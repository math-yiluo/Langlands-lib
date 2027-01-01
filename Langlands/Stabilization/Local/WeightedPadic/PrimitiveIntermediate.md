# Discrete induction inside an intermediate Levi

Write \(j:L\to G\) for the measured Levi inclusion, and \(m:M\to G\) for the Levi embedding of the original parabolic \(P\). An `Intermediate` consists of a parabolic \(S\) of \(L\), with Levi embedding \(s:M_S\to L\), and an identification \(e:M_S\simeq M\). `OverPoint z` asks for the identity
\[
 m e=\operatorname{Int}(z) j s.
\]
For discrete \(\sigma\) on \(M(F)\), `rep` is the normalized induction to \(L(F)\) of \(\sigma\circ e\). It has the four properties in `Induced` by transport of discreteness and `induced_discrete`.

For data \(A\) over the identity, `stages` realizes \(i_P^G\sigma\) as the induction of this intermediate representation. Use `LeviParabolicExtensionDatum.ofExtension` to extend \(S_A\) to a parabolic of \(G\). Its inducing Levi has embedding \(j s_A\), so `conjugate_iso` at the identity compares its full induction with the original induction. Now use `LeviParabolicExtensionDatum.leviInduction_iso`.

For \(A\) over the identity and \(B\) over \(z\), suppose there is a nonzero map from the intermediate representation for \(B\) to the one for \(A\). Its image has finite length and has a simple subquotient. Semisimplicity splits the image as a summand of the source and the simple subquotient as a summand of the image. This gives actual embeddings of a common irreducible. Uniqueness of discrete support in \(L\) supplies \(g\in L(F)\) and \(\varphi:M_{S_A}\simeq M_{S_B}\) with \(s_B\varphi=\operatorname{Int}(g)s_A\), together with a coefficient equivalence. Thus `conjugate_iso` identifies the full intermediate inductions.

The composite \(e_B\varphi e_A^{-1}\) identifies \(\sigma\) with its transport by \(zj(g)\). Under `Confines`, the ordinary stabilizer condition puts this product in \(j(L(F))\), so \(z\) itself lies there. `Intermediate.compare` records this membership and the isomorphism together. This argument applies the internal induction comparison to the conjugacy supplied by `temperedIrreducibleDiscreteSeriesUniqueness`.
