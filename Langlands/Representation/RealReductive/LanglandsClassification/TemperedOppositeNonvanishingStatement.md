# Nonvanishing of the scalar opposite integral

`TemperedOppositeNonvanishingStatement R` concerns an inner-type real reductive
group \(G\) and open-chamber Langlands data \((P,\sigma,\nu)\)
(`IsLanglandsData`): \(\sigma\) is an irreducible tempered Hilbert
representation of \(M={}^0Z_G(A)\) and \(\operatorname{Re}\nu(H_\alpha)>0\) for every
positive root \(\alpha\) and trace dual \(H_\alpha\). For every Haar measure \(\mu\) on
the opposite unipotent radical \(\overline N\) (`P.coverNbar (MonoidHom.id G)`),
it asserts that there are

- a smooth vector \(F\) of the normalized induction in the induced picture
  (`ParabolicPair.normalizedInductionSmooth`), whose class
  (`ParabolicPair.normalizedInductionEmbed`) lies in the Harish-Chandra space,
  the \(K\)-finite vectors, of the normalized induction, and
- a \(K\cap M\)-finite vector \(z\) of the inducing space
  (`Langlands.Analysis.IsOrbitFinite` for \(\sigma\) restricted to the maximal
  compact subgroup of \(M\)),

with

\[
\int_{\overline N}\langle z,F(\bar n)\rangle\,d\mu(\bar n)\neq 0 .
\]

The pairing is linear in its second argument. A nonzero Bochner integral is in
particular the integral of an integrable function.

## Origin

Wallach, *Real Reductive Groups I* (1988), Lemma 5.3.1(2), printed pp. 144–145:
for a nonzero \(K\cap M\)-finite \(w\) the functional
\(f\mapsto\int_{\overline N}\langle f(\bar n),w\rangle\,d\bar n\) is nonzero on the
\(K\)-finite vectors. Its proof takes a smooth vector supported in the open cell
\(\overline N MAN\), built from \(w\) and a function \(h\in C_c(\overline N)\) of
integral one, whose integral against \(w\) is \(\langle w,w\rangle>0\), and passes
to \(K\)-finite vectors by their density in the smooth vectors and the continuity
of the functional there (Lemma 5.3.1(1)). Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), IV.4.4(2), printed
p. 84, uses the same nonvanishing. The source works with left-covariant
functions; the induced picture here is right-covariant, and inverting the group
argument passes between the two.

This file states the property and does not prove it.
