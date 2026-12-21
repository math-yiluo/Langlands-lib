# Multiplicity one and passage to the irreducible twisted trace

This is the standard-module argument of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, Proposition 4.1.3, p. 81, with the filtered form of Lemma 4.1.4 from `GeometricTrace`. The proof uses actual maps of the signed GL complexes and the untwisted finite-length Grothendieck group.

`SimpleHead I P` consists of a surjective intertwiner onto an irreducible smooth representation $P$ with Jordan–Hölder multiplicity one in $I$. If $[I]=[K]+[P]$, applying `factorMap` at $P$ gives multiplicity zero in $K$. `SimpleHead.absent` converts any actual subquotient onto $P$ into a positive multiplicity, giving a contradiction. `SimpleHead.quotient` restricts the standard operator to the kernel of the projection and uses this exclusion there.

Let $0\to X\to Y\to Z\to 0$ be a `GLComplex.Sequence`, with $X$ irreducible and $Y$ the standard input. `Induced` identifies the entire $Y$ with a normalized induction from a finite-length quasicuspidal representation of a Levi of shape $B$. This supplies a support witness. In degree $m=\operatorname{length}(B)-1$, `Induced.last_class` proves $[Y_{\rm last}]=[Y]$. Indeed `GLComplex.signed_class` and `alternatingOperator_normalizedInductionK0_quasicuspidal` give two equal sign factors, whose product is one.

Suppose the projection of $X$ in degree $m$ followed by an intertwiner to $P$ resolves $P$. Exactness of the terminal sequence gives $[Y_{\rm last}]=[P]+[Z_{\rm last}]$. Thus `Sequence.absent` excludes $P$ in the rightmost terminal quotient as well.

`Sequence.detects` starts with any support witness for $X$ and a nonzero intertwiner from its terminal object to $P$. The two witnesses agree in degree by irreducibility. The proof obtains resolutions and admissibility, uses the actual degree maps for compatibility of the twists and derives equivariance of the quotient operator by surjectivity. It then applies `SingleQuotient.detects` to the two exclusions and `GLComplex.geometric_sign`. This produces a detecting vector with factor $(-1)^r$, where $r$ is the number of paired columns. The proof works with a specified involutive twist and one Haar measure.

The input exact sequence, the realization as a quasicuspidal induction, the geometric filtrations, the multiplicity-one quotient with its compatible operator and the nonzero terminal intertwiner are hypotheses. The application to a parameter must identify these data and the number $r$ on that parameter.
