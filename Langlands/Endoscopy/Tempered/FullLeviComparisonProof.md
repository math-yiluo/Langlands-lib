# Proof of the comparison of the connected averages

The theorem `fullLeviComparison` proves `FullLeviComparisonStatement` in
all universe parameters. It uses `leviNaturality`
(`LeviNaturalityStatement`, module `LeviNaturalityProof`) and
`leviOccurrenceDescent` (`LeviOccurrenceDescentStatement`, module
`LeviOccurrenceDescentProof`), together with the twisted character
independence `twistedDistribution_linearIndependent_of_iterate`.

## The ratio

Write \(D\) for `extensionCharacter` with unit coefficients, so that
\(D(F)=\sum_c\operatorname{tr}(\tau_c(F)A_c)\). The assumed common match
\(G\) for \(F\) and \(\chi F\) gives \(D(F)=T(G)=D(\chi F)\) by applying the
full identity twice. This invariance is the hypothesis of
`leviNaturality`, which therefore gives the compatibility of the
extensions \(A_c\) with restriction to \(H\).

For the splitting index \(i\) of \(R_c\) use the label
\(d(c,i)=\text{tag}(c,e_c^{-1}i)\). Surjectivity onto the labels and the
equivalences of the summands pass from the occurrence indices \(K_c\) to
these splitting indices through \(e_c\). Applying `leviOccurrenceDescent`
gives the isomorphisms \(C_d\), their compatibility with all intertwiners
\(p:\pi_d\to R_c\), and the trace identity for each \(c\); reindexing the
sum for each \(c\) back along \(e_c^{-1}\) gives
\[
  \sum_c\sum_{i\in K_c}
  \operatorname{tr}\bigl(\pi_{\text{tag}(c,i)}(\text{pull}(f))C_{\text{tag}(c,i)}\bigr)
  = D(F_f),
\]
where \(F_f\) is the extension by zero of `pull f` through \(\alpha\)
(`cosetTest H hH 1` applied to the pullback along \(\alpha^{-1}\)).

For a matching pair \(f,g\) the geometric compatibility assumption gives
\(D(F_f)=T(uG_g)=uT(G_g)\) with \(G_g=\text{extend}(g)\), by linearity of
\(T\). Dividing by \(s\) and factoring out \(1/t\) gives
\[
  \frac1s D(F_f)=\frac{ut}{s}\cdot\frac{T(G_g)}{t},
\]
which is the identity with factor \(ut/s\); this is `field_simp` once
\(s,t\neq0\) in \(\mathbb C\).

## The converse

Assume that the list is nonempty and that the matched source tests span
the test space on \(L\).

The auxiliary lemma `nonzeroFullSum` shows \(D\neq0\). By
`twistedDistribution_linearIndependent_of_iterate`, applied with the
finite order of \(\theta\), the twisted characters of the inequivalent
irreducible admissible \(\tau_c\) with the injective intertwiners \(A_c\)
are linearly independent, so the coefficient vector of ones on a nonempty
index set cannot give the zero distribution.

The auxiliary lemma `visibleOnMatches` then finds a matched pair with
\(D(F_f)\neq0\). If \(D(F_f)\) vanished for all matched pairs, the linear
map \(\varphi\mapsto D(E\varphi)\), where \(E\) is extension by zero through
\(\alpha\), would vanish on a spanning set and hence identically. Since
\(H\) is open, it is also closed. For any test \(F\) on \(M\), restricting
\(F\) to \(H\), transporting to \(L\) and extending again gives a test
\(E l\) with \(E l+E l=F+\chi F\): both sides are \(2F\) on \(H\), where
\(\chi=1\), and \(0\) off \(H\), where \(\chi=-1\). Hence
\(2D(F)=D(F)+D(\chi F)=2D(El)=0\), so \(D=0\), a contradiction.

At this pair \(T(G_g)\neq0\), because \(D(F_f)=uT(G_g)\). If the identity
with factor one holds for all matches, comparing it with the identity with
factor \(ut/s\) at this pair and cancelling the nonzero factor
\(t^{-1}T(G_g)\) gives \(ut/s=1\), that is \(ut=s\). Conversely, if
\(ut=s\) the factor \(ut/s\) equals one and the identity with factor one is
the one already proved.
