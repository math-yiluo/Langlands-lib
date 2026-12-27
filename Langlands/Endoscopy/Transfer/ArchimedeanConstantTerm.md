# Levi restriction of archimedean matching

`Langlands.Endoscopy.Transfer.Archimedean.ConstantTermStatement` is a
reduction of the constant term identity to geometric, measure and factor
comparisons for the real or complex points of a twisted Levi inclusion.
It combines [archimedean matching](ArchimedeanMatching.md) with the
[smooth parabolic](ArchimedeanParabolic.md) and
[auxiliary parabolic](ArchimedeanAuxiliaryParabolic.md) formulas.
The ordinary case takes identity twists and trivial source character.

## The two constant terms

`SmoothGroup` carries the group scheme, twist and real Lie group structure.
`SmoothTarget` includes the auxiliary extension, measures upstairs and
central character. A `Problem` supplies a norm chart, source measures and
character, a factor \(b\) without the discriminants, its transformation
laws and compatible measures. Its matching relation is `Matches`.

For problems \(A,B\) at the ambient and Levi levels, a `Restriction`
gives two smooth charts \(P,Q\) with Iwasawa measures and compatible
characters. The source character is trivial on the unipotent subgroup.
There are linear maps on tests determined by `terms`. For the source,
\[
 h(y)=r_P(y)\int_{U_P\times K_P}\omega(k)
 f\bigl(\operatorname{conj}_k(j_P(y)\cdot u)\bigr)\,du\,dk .
\]
For \(k'\), the target constant term of \(g\), use \(Q\) upstairs and
replace the weight by one. This preserves the inverse central character
and compactness of the projected support.

## Common rows

A lower row \(p\) is common if \(j_Q(p)\) is an ambient row \(q\).
`Compatible` requires the following comparisons for each such pair.

* On the two source matching loci and on the two auxiliary geometric
  conjugacy classes, the inclusion sends regular points to regular
  points in the corresponding locus, covers the ambient rational
  classes, and reflects rational conjugacy. `OrbitComparison` requires
  transport of the full centralizer Haar measure and the commutator
  Jacobian identity. The scalars on the source are `sourceRoot` at the
  representatives, and on the target they are `targetRoot` at \(q,p\).
* Ratios of the factors agree on pairs carried to each other by the
  two inclusions, including comparisons across rows. If any such pair
  exists, the two normalizations must give \(b_B=b_A\) as complex
  units at one pair. These hypotheses imply equality at every such pair.

Given a match \(f,g\) for \(A\), the comparison on common rows is
\[
 SO_p(k')=\sum_{x\in R_p}
   b_B(p,x)\frac{d_B(x)}{d'_B(p)} O_x(h).
\]
Here \(d_B,d'_B\) are the source and target roots. This holds for
every choice of the two transversals, including an empty source
transversal. Indeed, their images give ambient transversals. The
normalized parabolic identities and the factor comparison identify
the two sides after multiplication by \(d'_B(p)\).

## Extension and sums

Assume common rows are dense in the space of lower rows, with its
subspace topology, and that stable orbital integrals of lower tests
are continuous there for every choice of transversals. Then \(h,k'\)
match for \(B\) if and only if the right hand side is continuous for
every choice of source transversals. This is also equivalent to the
existence of any match for \(h\). Equality of continuous functions on
the dense subset is the extension argument.

For a finite family with the same ambient problem and lower target,
the stable integral of the weighted sum of the target constant terms
equals the weighted sum of the displayed right hand sides. For each
index the point must be a lower row, either common or covered by the
extension hypotheses including continuity of the matching sums.
The embeddings and weights are supplied. The reduction does not
construct the Levi charts for a datum or establish the geometric
comparisons, density or regularity of the row functions.
